# R의 기하 증명에서 전체 강한 해결까지

2026-10-17. 이 장은 **현재의 읽기 순서와 전체 해결의 접합부**를 모은다.
[R-HANDOFF](R_OUTER_HANDOFF.md)는 흑 차례 R₀∪C의 모든 출발에서 7 ply 안에
선행 비패/승리 전략으로 이양한다. 따라서 고정 흑의 비패를 준다.
아래 R-I를 거치면 기존 보조정리 R에 연결되며, W·DN·G8·NE와 함께 DZ′를 뒷받침한다.
전체 승패 목록과 정확 거리는 여전히 TB1·DN·DZ′ 및 DB·DL의 별도 논증을 따른다.

이전 [R-G](R_GEOMETRIC_PROOF.md)의 33형태·반복 복귀 증명도 완성된 대체 증명으로 보존한다.
[33형태 검토 의무 지도](R_SHAPE_OBLIGATIONS.md)는 **그 이전 경로**의 RS/RE 분기 지도다.
새 경로의 검토 의무는 아래 읽기 표와 R-HANDOFF 본문에 있다.

## 1. R을 먼저 읽는 순서

먼저 [규칙과 즉시 퇴장·중앙 승리](PROOFS.md#2-즉시-퇴장과-중앙-확보),
[G3의 응수 필요조건](THREAT_ANSWERS.md#1-보조정리-g3-응수-후보),
[R₀·C·W0·W1·A(s)·X의 정의](LEMMA_R_INVARIANT.md#1-정의와-범위)를 읽는다.
그다음 아래 순서로 **기초 전략을 먼저 확보하고 거기에 이양하는 전략을 쌓는다**.

| 순서 | 읽을 근거 | 확인할 조건과 역할 |
|---|---|---|
| 1. 중앙·형태 기초 | [PF3·PF4](DEFENDER_SHAPES.md), [PK4](DEFENDER_SHAPE_CLASSIFICATION.md#정리-pk4-끝-쌍-형태-비패-정리) | 안전한 두 중앙은 유한 승리. 걸침·끝 쌍 형태는 흑 차례에 비패이며 회색 차례에는 상대 즉시 퇴장 부재가 필요하다. PF4의 지정 왕복도 비패다. PF3이 쓰는 유한 방어 전술 T3/Q3은 같은 장의 출처를 따른다. |
| 2. 받침과 왕복 | [CP1–CP5·CE](R_COMMON_PRINCIPLES.md), [AK·SB·ST](R_BRACE_AND_SHUTTLE.md) | 받침의 세 봉쇄를 구분하고, 허용된 받침 도착·AK 왕복을 기초로 쓴다. ST에는 금지 역상 배제 조건이 있다. 단순히 받침이 있다는 것만으로 모든 회색 차례를 승인하지 않는다. |
| 3. 공통 출구와 중앙 진행 | [EX4·DP](R_GATE_COMMON_PRINCIPLES.md), [SP·SF-SP·CENTRAL-HANDOFF](R_SPLIT_PROGRESS.md) | T/CA의 네 출구와 W/CH의 두 대각선을 한 번씩 증명한다. DP의 안전성·F 점유 조건과 F의 비패를 구분한다. 기존 일곱 문의 높이가 감소하며 중앙 432출발을 기초에 연결한다. |
| 4. 바깥의 진입과 진행 | [OE-DIRECT](R_OUTER_DIRECT_ENTRY.md), [EE](R_EMPTY_CENTER_ENTRY.md), [CA·CH·CJ와 이양 정리](R_OUTER_HANDOFF.md) | OE는 DS·DG·DO로 점유에서 직접 문에 들어가며 옛 J 조건·IC·교체를 쓰지 않는다. EE의 기존 출발 존재와 선행 문의 국소 역상은 보존한다. 세 새 문은 기존 F/N 또는 기초로 내려간다. |
| 5. 전체 해결로 연결 | 이 장의 R-I·4절, [국소 인증](LOCAL_CERTIFICATES.md), [DZ′](DZ_LOCAL_STRUCTURE.md) | R의 고정 선수 비패를 국소 인증에 공급한다. 같은 국면에서 양쪽 각각의 비패를 얻어 D를 결론내리는 단계는 DZ′다. |

전략을 실제로 이어가는 순서는 [R-HANDOFF 7절](R_OUTER_HANDOFF.md#7-문과-대칭틀을-기억하는-전략),
한 경로의 보드·수·대칭틀은 [8절](R_OUTER_HANDOFF.md#8-실제로-7-ply를-쓰는-한-경로)에 있다.
R의 비패로부터 예외 분류까지 넘어갈 때는 [RI 6절의 X 유한 패배 전술](LEMMA_R_INVARIANT.md#6-세-예외는-왜-지는가-여섯-행의-전술)도 필요하다.

CP3의 열세 점유 형식, OE-DIRECT의 두 공동 봉쇄·집단 분해, EE의 피해/모서리 분류와 SP의 국소 경우분석은 남는다.
옛 OE 여섯 IC 행과 J→새 문 두 교체는 보존된 이전 경로이며 현재 OE 출발의 전제가 아니다.
RS/RG/RC에서 빌리는 국소 배제 논증과 그 장들의 완성된 비패·복귀 결론을 구분한다.
원래 RI2의 점수 선택·273대표 진입 확인, 완성된 B/F/Q·DZ의 값 목록은 새 R 이양의 전제가 아니다.

**보존된 이전 경로를 읽으려면:** 기초·G3·정의 → RG/RC의 복귀 → RS/RE의 출발 구성 → R-G → R-I 순서다.
그 경로의 표·ID·논증은 아래 2.2절과 33형태 지도에 그대로 남는다.

## 2. 논리 의존 DAG

화살표는 **그 결과를 증명하는 데 사용하는 선행 근거**다. 실행 코드의 import 목록이 아니다.
TB1_CORE는 B·S의 유한 승패 증명이고, WL은 그 결과와 N·E의 한 수 규칙으로 만든 승패 목록 및 유한 전략이다.
후속 TB1-global의 경계 거리와 DZ의 완성된 무승부 결론을 앞쪽으로 가져오지 않는다.

### 2.1 현재의 유한 이양 경로

`LOCAL`은 옛 장에서 가져오는 **국소 배제·금지 역상·J 조건식**만 뜻한다.
`ENTRY`는 직접 OE와 기존 EE의 **출발 존재 부분**, `BRACE`는 AK→SB→ST의 선행 논증이다.
`COMMON`은 EX4의 기초 진입과 DP의 국소 안전성·F 점유 조건이다. F의 비패를 전제하지 않는다.
LOCAL→ENTRY는 EE가 재사용하는 국소 조건을 포함한다. OE-DIRECT 자체는 옛 J·IC·두 교체를 쓰지 않는다.
어느 노드도 RG/RC의 양의 복귀 정리 전체를 대신 숨겨 넣은 것이 아니다.
`T3`는 DEFENDER_TACTICS의 Q3→T3라는 유한 전술로, 완성된 F/Q 영역의 값과 다르다.

<!-- R-HANDOFF-INTEGRATION-DAG -->
```mermaid
graph TD
    RULES["규칙·차례·첫 퇴장·강제 패스·무한 대국"]
    BASE["즉시 퇴장·안전한 중앙의 유한 승리"]
    G3["G3: 동시 응수의 필요조건"]
    DEF["기하 정의: A,n,R₀,C,X"]
    X["RI 6절: X의 유한 패배 전술"]
    T3["선행 유한 방어 전술 Q3·T3"]
    PF["PF3 걸침·PF4 왕복"]
    PK["PK4 끝 쌍 비패"]
    CP["CP1–CP5·CE: 점유와 안전한 중앙 응수"]
    BRACE["AK·SB·ST: 받침·왕복 기초"]
    COMMON["EX4 네 출구·DP 두 대각선의 국소 원리"]
    LOCAL["국소 배제·네 금지 역상·옛 J 조건식"]
    SP["SP·SF-SP: 중앙 432출발의 유한 이양"]
    ENTRY["OE-DIRECT·EE: 바깥 출발의 진입 존재"]
    OUTER["CA·CH·CJ의 감소·바깥 612출발 이양"]
    RH["R-HANDOFF: R₀∪C 전체의 7-ply 이양·흑 비패"]
    R["R-I: 기존 보조정리 R"]
    TB1_CORE["TB1-core: B·S의 유한 승패"]
    WL["W/L 목록·N/E 한 수 규칙과 유한 전략"]
    DN["DN: 패배 목록의 직전은 승리 목록"]
    W["W: 승리 목록의 증인"]
    G8["G3/G7 국소 실패 판정·G8 외길 분류"]
    PC["규칙 P′의 국소 인증·예외 5행"]
    NE["NE: N/E의 머무는 수"]
    DZ["DZ′: 양쪽 각각의 비패"]
    STRONG["정리 35′: 전체 W/D/L"]
    RULES --> BASE
    RULES --> G3
    RULES --> DEF
    BASE --> X
    G3 --> X
    DEF --> X
    BASE --> T3
    BASE --> PF
    T3 --> PF
    BASE --> PK
    PF --> PK
    BASE --> CP
    G3 --> CP
    DEF --> CP
    BASE --> BRACE
    CP --> BRACE
    PF --> BRACE
    PK --> BRACE
    BASE --> COMMON
    CP --> COMMON
    PF --> COMMON
    BRACE --> COMMON
    COMMON --> SP
    COMMON --> OUTER
    BASE --> LOCAL
    G3 --> LOCAL
    DEF --> LOCAL
    CP --> LOCAL
    CP --> SP
    PF --> SP
    PK --> SP
    BRACE --> SP
    LOCAL --> SP
    CP --> ENTRY
    DEF --> ENTRY
    LOCAL --> ENTRY
    ENTRY --> OUTER
    LOCAL --> OUTER
    SP --> OUTER
    BRACE --> OUTER
    PF --> OUTER
    PK --> OUTER
    BASE --> RH
    DEF --> RH
    BRACE --> RH
    SP --> RH
    OUTER --> RH
    RH --> R
    X --> R
    G3 --> R
    DEF --> R
    BASE --> TB1_CORE
    RULES --> TB1_CORE
    TB1_CORE --> WL
    WL --> DN
    WL --> W
    G3 --> G8
    BASE --> G8
    WL --> G8
    R --> PC
    W --> PC
    DN --> PC
    G8 --> PC
    WL --> PC
    WL --> NE
    DN --> NE
    PC --> DZ
    NE --> DZ
    WL --> DZ
    DZ --> STRONG
    WL --> STRONG
```

R-HANDOFF는 유한 이양을 보장하고, 이양받는 각 기초가 흑의 비패를 보장한다.
이 두 사실을 합친 결론이 아래 R-I에 들어간다. **전체 W/D/L이나 거리 라벨을 R 쪽으로 되돌리는 화살표는 없다.**
정확 거리 12의 DB/DL 경로는 [압축 해결 5절](COMPRESSED_SOLUTION.md#5-정리-35-압축-경로의-강한-해결)에 별도로 있다.

### 2.2 보존된 대체 경로: 33형태와 반복 복귀

다음은 이전의 완성된 R-G 경로다. 새 경로의 필수 선행 단계가 아니며,
두 경로는 같은 R-I 접합부에 각자의 R₀∪C 비패 결론을 공급한다.

<!-- R-INTEGRATION-DAG -->
```mermaid
graph TD
    RULES["규칙·차례·첫 퇴장 종료·강제 패스·무한 대국 무승부"]
    BASE["보조정리 1·정리 4: 승리 기초"]
    G3["G3: 동시 응수의 필요조건"]
    DEF["기하 정의: A,n,R₀,C,X"]
    X["RI 6절: 양보 기초·X의 유한 패배"]
    RG["RG: 여섯 도착 형태"]
    RC["RC: 다섯 형태·두 연결"]
    RS["RS: 중앙 한 칸 16형태"]
    RE["RE: 중앙 공백 17형태"]
    R_G["R-G: R₀∪C의 고정 선수 비패"]
    R["연결 따름정리: 기존 보조정리 R"]
    TB1_CORE["TB1-core: B·S 승패의 유한 증명"]
    WL["W/L 목록·N/E 한 수 규칙과 유한 전략"]
    DN["DN: 패배 목록의 직전은 승리 목록"]
    W["W: 승리 목록의 증인"]
    G8["G3/G7 국소 실패 판정·G8 외길 분류"]
    PC["규칙 P′의 국소 인증·예외 5행"]
    NE["NE: N/E의 머무는 수"]
    DZ["DZ′: Z에서 양쪽 각각의 비패"]
    STRONG["정리 35′: 전체 W/D/L 분류"]
    RULES --> BASE
    RULES --> G3
    RULES --> DEF
    BASE --> X
    G3 --> X
    DEF --> X
    BASE --> RG
    G3 --> RG
    DEF --> RG
    X --> RG
    RG --> RC
    BASE --> RC
    DEF --> RC
    RG --> RS
    RC --> RS
    DEF --> RS
    G3 --> RS
    RG --> RE
    RC --> RE
    DEF --> RE
    G3 --> RE
    RS --> R_G
    RE --> R_G
    RG --> R_G
    RC --> R_G
    BASE --> R_G
    RULES --> R_G
    R_G --> R
    X --> R
    G3 --> R
    DEF --> R
    BASE --> TB1_CORE
    RULES --> TB1_CORE
    TB1_CORE --> WL
    WL --> DN
    WL --> W
    G3 --> G8
    BASE --> G8
    WL --> G8
    R --> PC
    W --> PC
    DN --> PC
    G8 --> PC
    WL --> PC
    WL --> NE
    DN --> NE
    PC --> DZ
    NE --> DZ
    WL --> DZ
    DZ --> STRONG
    WL --> STRONG
```

X → RG는 RG4가 쓰는 `ade/bcf` 양보 기초를 나타낸다. 그 기초와 X의 전술은 기초 승리·G3·합법 수만으로 먼저 증명한다.
RG/RC에서 패배의 **기초**를 쓰는 것과 완성된 B/F/Q의 값 목록을 쓰는 것은 구분한다.
TB1_CORE 상자에는 정리 11의 후보 목록, F의 좌표와 유한 전술·양보 검사가 포함된다.
G8 상자에는 그 장이 요구하는 국소 실패 판정과 F의 외길 분류가 포함된다. 이를 R-G의 전제로 사용하지 않는다.
이 DAG는 기존 전체 증명의 각 유한 의무를 없앴다는 선언이 아니다.

## 3. 연결 따름정리: 두 “남는 응수”가 같은 집합이다

**적용 범위.** W0·상대의 중앙 두 칸 소유를 제외한 흑 차례, 무리 Ⅱ–Ⅴ를 생각한다.
원래 [국소 인증](LOCAL_CERTIFICATES.md)의 남는 응수 집합을 B(s)라 쓰자.
이는 G3의 모든 기존 위협에 동시에 응수하고, 뒤에 생기는 즉시 퇴장·안전한 중앙 탈취도 허용하지 않는 합법 수의 **서로 다른 도착**이다.
두 R 증명이 공유하는 A(s)도 같은 도착을 한 번씩 세며, 필요할 때 강제 패스를 포함한다.

**따름정리 R-I.** 이 범위에서 B(s)=A(s)다. 따라서 R-HANDOFF가 주는 비패와 X의 작은 전술로 기존 보조정리 R의 두 항이 성립한다. R-G의 비패 결론을 사용해도 같은 따름정리를 얻는다.

**증명.** t∈A(s)이면 상대의 즉시 퇴장·중앙 둘 소유·안전한 중앙 탈취가 없다.
기존 위협에 응수하지 않은 수에는 G3에 의해 그 위협이 남으므로, t는 모든 기존 위협에 동시에 응수한다.
또한 t 뒤의 새 즉시 퇴장과 새 안전한 중앙 탈취도 없으므로 원래의 남는 응수다.
반대로 원래 남는 응수는 모든 기존 위협을 없애고 새 양보도 허용하지 않으므로 A(s)의 조건을 만족한다.
흑의 수가 회색의 중앙 소유를 새로 만들어 줄 수는 없으며, 현재 회색 중앙 소유는 범위에서 제외했다.
동일 도착을 한 번씩 세므로 집합과 그 크기가 같다. 이 동치는 TB1의 거리 라벨을 필요로 하지 않는다.

이에 따라 G7 밖이라는 조건은 이 범위에서 A(s)≠∅로 읽는다.
Ⅱ·Ⅴ에서 X 밖이면 정의상 R₀에 속하므로 R-HANDOFF로 선행 비패/승리 기초에 이양하여 지지 않는다.
Ⅲ·Ⅳ에서 남는 응수가 둘 이상이면 역시 R₀에 속해 지지 않는다.
Ⅱ·Ⅴ에서 제외된 X는 RI 6절 및 R-G 5절의 여섯 행 감소 전술로 실제 패배한다.
흑 고정 8국면에 색 이름을 바꾼 8국면을 더하면 기존의 세 유형·16국면 예외다. ∎

이 연결은 원래 보조정리 R의 **비패 및 예외 분류**를 뒷받침한다.
국소 인증의 세부 W/D/L 분포표는 기존 목록과의 대조 자료로 남는다. R-G만으로 그 표의 모든 W/D 값을 새로 도출하지 않는다.

## 4. 규칙 P′에서 DZ′로

[국소 인증 3절](LOCAL_CERTIFICATES.md#3-규칙-p의-국소-인증)의 보호 선수를 고정한다.
s∈Z에서 고른 수의 도착을 t, 상대의 모든 응수 뒤 우리 차례를 y라 하자.

- y가 W0면 기초 정리로 지지 않는다.
- y가 R₀이면 R-I와 R-HANDOFF로 지지 않는다(대체 증명: R-G).
- 나머지 Ⅳ 외길은 기존 G8의 대우와 F 도착 분류로 처리한다.

모든 y의 비패가 확보되면, t가 승리 목록 𝒲에 속할 수 없다.
그렇다면 보조정리 W의 증인 수가 우리를 패배 목록 𝓛에 넣어야 하는데, 𝓛에는 이미 상대의 유한 승리 전략이 있어 y의 비패와 모순이다.
또 t∈𝓛이면 DN에 의해 직전 s∈𝒲가 되어 s∈Z와 모순이다. 따라서 t∈Z다.
이것이 규칙 P′의 국소 인증이며 예외 5행의 별도 전략은 유지한다.
N·E는 기존 NE를 사용한다. 같은 출발 국면에서 **양쪽 선수 각각**에 이 머무는 수 전략을 적용하여 DZ′의 무승부를 얻는다.
TB1과 결합한 정리 35′가 전체 강한 해결이다.

어느 R 증명을 사용하든 완성된 DZ′를 다시 R의 근거로 들지 않는다.
선택 수를 매번 최적 DTM 수로 해석하지도 않는다. DB/DL과 v3의 세 정량 전제는 별도 경로로 그대로 둔다.

## 5. 검산과 검토의 범위

[기존 통합 검사](../verification/r_integration/README.ko.md)는 **2.2절의 이전 DAG**의 순환·금지 전제, 33형태의 누락/중복,
도착 제외 조건, 기존 구성 전략과 지도에 적은 수·도착의 대응, 두 응수 정의의 일치를 대조한다.
기존 전체/RS/RE 검사와 국소 인증·DZ′ 검사는 별도 실행한다.
문서의 해시·연결 검사와 유한 대조는 **모든 자연어 문장의 형식 인증이 아니다**.
[새 읽기 경로의 감사](../verification/r_handoff_reading_20261017/README.ko.md)는 2.1절 DAG의 비순환성·필수 접합부·금지 전제와 7-ply 예제의 실제 수·기억한 문/틀을 대조한다.
새 경로 전체의 기하 검산은 [R-HANDOFF 검사](../verification/r_outer_handoff/README.ko.md)를 따른다.
이 통합은 기존 보강의 읽는 순서를 정돈한 것이며 새 해결·새 최적 거리·새 외부 심사를 주장하지 않는다.
