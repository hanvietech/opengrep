# Jikimi 규칙 엔진 로컬 포크

기준은 Opengrep v1.30.2 커밋 `062fc871dbe9951887d0b985ea30977d3c36d315`다. 로컬 후보 `1.30.2-jikimi.1`은 원본 파서가 만든 Xtarget을 taint 규칙 조건, 호출 그래프, 내장 함수 모델에 전달한다. 규칙의 languages 배열 순서와 관계없이 실제 AST에 사용된 언어를 기준으로 삼는다. 부분 파싱 위치와 파일 출처를 유지하며, 한 대상에서 호출 그래프와 객체 초기화 매핑을 공유한다.

로컬 후보 `1.30.2-jikimi.2`는 `--jikimi-java-index`로 표준입력에서 JSON 문자열로 인코딩한 Java 소스를 한 줄에 한 파일씩 받는다. 완전히 파싱한 파일은 패키지, 일반 import, 최상위·중첩 타입 이름을 한 줄의 JSON으로 반환한다. 부분 파싱은 `null`이다. Pro의 Java 메서드 분석기가 이 로컬 결과로 파일 간 호출 대상을 찾는다.

로컬 후보 `1.30.2-jikimi.3`은 규칙을 읽을 때 모든 taint 규칙(`mode: taint`와 `taint:` 문법)의 sanitizer 뒤에 엔진 공통 sanitizer를 덧붙인다. 공식 규칙 파일은 고치지 않고 엄격한 허용 목록 검사, 숫자 변환 같은 완화 코드를 인식하게 하려는 것이다. 데이터는 `{"<언어>": {"all": [...], "cwe": {"<번호>": [...]}}}` 모양의 JSON 하나이며 항목은 규칙의 `pattern-sanitizers` 항목과 같은 문법이다. 규칙 언어의 `all`은 항상, `cwe`/N은 규칙 metadata `cwe`가 CWE-N을 가리킬 때만 붙는다. 규칙 자신의 sanitizer가 먼저 오고 덧붙인 항목의 id는 `jikimi-builtin:`으로 시작한다. 그 규칙 언어에서 파싱되지 않는 항목은 디버그 로그만 남기고 건너뛴다. 기본 데이터는 빌드 때 `src/parsing/jikimi_builtin_sanitizers.json`에서 실행 파일에 넣는다. 환경 변수 `JIKIMI_BUILTIN_SANITIZERS=<JSON 파일 경로>`는 내장 데이터를 그 파일로 바꾸고, `JIKIMI_BUILTIN_SANITIZERS=off`는 기능을 끈다. 끄면 `1.30.2-jikimi.2`와 같은 결과를 낸다. 파일을 읽지 못하거나 JSON이 아니면 경고를 남기고 공통 sanitizer 없이 검사한다.

의존성은 상위 프로젝트의 INSTALL.md와 Makefile을 따른다. 서브모듈과 OCaml 빌드 환경을 준비한 뒤 다음 명령으로 네이티브 실행 파일을 빌드한다.

```sh
dune build --profile release _build/install/default/bin/opengrep-core
```

산출물 `_build/default/src/main/Main.exe`를 `jikimi-rule-engine`으로 복사하면 로컬 CLI 진입점으로 실행한다. 제품 설치 경로에서 사용하는 `opengrep` 이름도 지원한다. `--version`은 Jikimi 버전을 표시한다. 상위 LICENSE·COPYRIGHT를 보존한다. CE·Pro의 규칙팩은 이 소스 트리와 독립적으로 버전을 관리한다.

로컬 후보 `1.30.2-jikimi.4`는 파일 안 흐름 추적의 끊김을 메운다(2026-12-06). (1) 바깥 변수를 잡은 클로저 · 람다의 반환값: 람다를 호출하는 문장(람다를 담은 변수의 호출, `f.call` · `supplier.get()` 같은 메서드 호출 포함)의 결과가 람다 본문의 `return` 에 닿은 오염을 받는다. (2) 언어별 반복 메서드(`each` · `forEach` · `map` 등 고차 함수 모델에 있는 이름)에 넘긴 블록의 매개변수는 수신자의 오염에서 시작한다(`xs.each { |t| data = t }`). (3) 식으로 쓰인 `try`(Ruby `식 rescue 대체값` · `x = begin … rescue … end`, Kotlin · Scala `val x = try { … }`)의 값은 본문과 각 처리 블록의 마지막 식이다. (4) 수신자가 타입 이름인 정적 호출(`Paths.get(x)`)에는 메서드 이름만 보는 컬렉션 모델(`get` · `remove` · `pop`)을 쓰지 않는다. (5) 공통 sanitizer 의 변환 항목(숫자 변환 등 문맥 없는 항목)은 `exact` 로 맞춰 `len(sink(x))` 처럼 감싼 안쪽의 싱크를 가리지 않는다. (6) 검사 뒤 분기: `x == 상수` 가 참인 분기에서 x 는 깨끗하고, `x == 상수 || 검사(x)` 가 참이면 검사를 통과한 것으로 보며, `$X = 정규화(...)` 뒤의 한 줄 검사도 분기 검사로 다룬다. Ruby `raise` · `fail` 은 돌아오지 않는 호출이다. BenchProctor(같은 규칙팩) 정탐 2,934 → 3,009, 안전 사례 오탐 336 → 337.

로컬 후보 `1.30.2-jikimi.5`는 다른 파일에 정의된 함수로 넘어가는 흐름을 잇는다(2026-12-07, `src/engine/Jikimi_interfile.ml`). 검사 중인 파일의 호출이 다른 파일 함수로 확실히 해소되고, 그 함수의 인자가 함수 안에서(그 파일의 다른 함수를 거쳐도 됨) 같은 규칙의 싱크에 통째로 닿으면, 호출부의 그 인자를 같은 싱크 정의로 규칙의 싱크에 더한다. 경고는 호출부에 난다. 함수 요약은 그 파일을 따로 파싱해 같은 규칙의 싱크 · 정화기 · 전파기 매칭과 엔진의 서명 추출(`Taint_signature_extractor`)로 만든다. 다른 파일 함수 요약에 싱크가 있으면 텍스트 사전 거르기(prefilter)에서 빠진 taint 규칙도 돌린다. 지금 해소하는 것은 Rust 뿐이다: `crate::a::b::f(..)` 와 최상위 `use crate::...` 로 들여온 `m::f(..)` · `f(..)` 가, 호출 파일에서 위로 가장 가까운 lib.rs · main.rs 폴더(Cargo.toml 위로는 가지 않음)를 크레이트 루트로 삼아 루트 파일이 `mod a;` 로 선언한 `a/b.rs` 또는 `a/b/mod.rs`(둘 중 하나만 있어야 함) 최상위의 유일한 `fn f` 일 때. 환경 변수 `JIKIMI_INTERFILE=rust`(또는 `on`)로 켜고, 없거나 `off` 면 아무것도 보지 않아 `1.30.2-jikimi.4`와 같은 결과를 낸다. 캐시는 도메인별이며 시간 · 메모리 제한의 중단은 삼키지 않는다. `--version` 문자열은 바꾸지 않았다. BenchProctor(자체팩) 정탐 4,477 → 4,508(Rust ldapi · xpathi · trustbound), 안전 사례 오탐 31 → 31, 현장 평가 17개 경고 변화 없음.
