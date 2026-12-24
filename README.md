# Philosophical Lean · 论证结构审计（IdeologyAudit）

把哲学／意识形态论证的结构做成可编译、可审计的 Lean 模块：五层主张分类、公理层冲突定位、共享桥标记、翻译保真、四站串联、转换下的保持。
不裁决价值对错，只把前提、公理、推理、边界显式化。

纯 core Lean 4.36，零 sorry，无自造 `axiom`，公理面在 {propext, Quot.sound, Classical.choice} 内。

## 文件

- `IdeologyAudit.lean` —— 主模块（纯 core Lean 4.36，零 sorry，无 axiom，公理面 {propext}）：
  五层分类 `ClaimKind`（定义／经验断言／价值公理／定理／修辞）、`Claim`、`Claim.proofBearing`、
  共享桥 `Excludes (E F : Prop) := E → ¬ F`、`Audit` 记录与 `auditA`／`auditB` 两条样例。
- `IdeologyParse.lean` —— 解析规则（待办②，2026-12-24）：自然语言论证 → 五层拆解。
  `hit`（线索词命中）、五张线索词表（定义／修辞／价值公理／经验断言／定理）、
  `classify : String → Option ClaimKind`（优先级链：定义 > 修辞 > 价值公理 > 经验断言 > 定理 > 未识别）、
  `Parsed`、`decompose : List String → List Parsed`，末尾 `#eval` 六条样例 + 一条整段拆解演示。
- `IdeologyCompare.lean` —— 多理论对比（待办③，2026-12-24）：`auditA` / `auditB` 的冲突定位形式化。
  `Comparison`（两条审计记录 + 各自语义价值公理 + 共享桥 `Excludes E F`）、`comparisonAB`；
  16 条定理证记录层同构、共享桥同一、冲突对称、判决三分（只 A／只 B／都不取相容，都取不可能）、对比结论仍是定理类主张。
- `IdeologyFidelity.lean` —— 翻译保真（2026-12-24 第四刀）：自然语言 → 形式陈述这一步的对错内核管不到，本模块把它做成对象。
  `Language`（语句类型 + 逐世界真假）、`Faithful`（翻译保真）、`Equiv`、`Entails`；11 条定理：
  保真带来的好处（恒等、复合、等值双向保持、推论双向保持、等值意义下单射）+ 三道边界（恒真翻译不保真、内核只看目标命题、保真不是句法性质）+ 保真只能作假设。
- `IdeologyPipeline.lean` —— 一条链（2026-12-24 第五刀）：文本 → 五层拆解 → 多理论对比 → 保真假设。
  `proofObligations`（只留定理类句子）、`Report` / `report`（跑前两站）、`ledger`（台账：已证 3 站、条件句 1 站、假设 3 站）；
  12 条定理：清单恰为定理类且是子集不更长、产物保长、`pipeline_summary` 四站合一、
  `chain_breaks_without_faithful` 抽掉保真推论保持就断、台账计数与「假设不承担证明」。
- `IdeologyPreserve.lean` —— 转换下的保持（2026-12-24 第六刀）：系统改表示／运行方式后，什么必须保持、什么可安全丢、最小代价下界。
  `Sys`（状态、步进、初始、目标）、`Reach`、`StepStar`、`Solvable`、`Invariant`、`CanReachGoal`、
  单向对应 `Sim`、双向对应 `Cover`；13 条定理，全部零公理。
  第四问（资源不足先丢什么）需要代价模型，本模块留白。
- `IdeologyAudit_check.lean` —— `#print axioms` 检查（主模块 11 条 + 解析模块 12 条 + 对比模块 16 条 + 保真模块 11 条 + 串联模块 12 条 + 保持模块 13 条）。
- `IdeologyAudit_v0.lean` —— 初稿（带全局 `axiom`，能编译，但环境不一致：`boom : False` 可证）。
- `IdeologyAudit_v1.lean` —— 第一版修正稿（无 axiom 参数化）；主模块是它的整理版。
- `IdeologyAudit_boundary_probe.lean` —— 边界探针（2026-12-24）：最小公式语言 + 推演关系 `Derives` + 反模型，
  证明 `not_derives_neg_f : ¬ Derives [e, f] (neg f)`（用反模型 e=真,f=真 排除），正例 `derives_neg_f_with_bridge`；
  仅证声性，公理面 {propext}。

## 解析规则（IdeologyParse）

线索词表：
- 定义：定义为／是指／即指／记作
- 修辞：口号／号召／坚信／！
- 价值公理：应当／必须／值得／优先／公平
- 经验断言：数据／统计／史料／实验／调查／观测
- 定理：因此／所以／推出／由此

只证规则本身的性质，不证「分类在语义上正确」：

| 定理 | 内容 | 公理面 |
|---|---|---|
| `classify_def` / `classify_rhet` / `classify_val` / `classify_emp` / `classify_thm` / `classify_none` | 优先级链：前级未命中，后级才生效（6 条） | propext, Classical.choice, Quot.sound |
| `classify_mem_kinds` | 命中时标签必在五类里（穷尽性） | 同上 |
| `classify_rhetoric_not_proof` | 修辞类不承担证明义务 | 同上 |
| `decompose_length` | 拆解保长 | 同上 |
| `decompose_text` | 拆解保序、不改原文 | 同上 |
| `decompose_kinds` | 拆出的每条只可能「未识别」或落在五类内 | 同上 |
| `parsed_proofBearing_iff` | 拆解后只有标成定理的句子带证明义务 | propext |

注：凡陈述里出现 `String` 的定理，公理面都带 `Classical.choice`、`Quot.sound`——这是 core Lean 的 `String` 实现本身引入的，在既定白名单内；不含 String 的 `parsed_proofBearing_iff` 仍只带 propext。

样例（`#eval` 输出）：
`效率是指产出与投入之比` → definition；`效率优先！` → rhetoric（修辞优先于价值词）；
`公平必须优先` → valueAxiom；`实验数据支持该结论` → empirical；`由此推出结论` → theorem；
`这是一句普通的话` → none（未识别，交人工）。

## 钉死的定理（主模块）

| 定理 | 内容 | 公理面 |
|---|---|---|
| `kinds_length` | 五类标签恰五条 | 无 |
| `only_theorem_bears_proof` | `proofBearing = true ↔ kind = .theorem` | propext |
| `rhetoric_not_proof` | `.rhetoric` 不进证明 | propext |
| `excludes_swap` | 共享桥可反向读 | 无 |
| `no_joint_theory` | 两公理 + 共享桥不可同时成立 | 无 |
| `conflict_at_axiom_layer` | 同上，显式 False 形式 | 无 |
| `theoryA_consistent` | 单边自洽（有模型） | 无 |
| `axioms_coexist_without_bridge` | 无桥时两公理可共存 | 无 |
| `unprovedBoundary_holds` | 未证边界命题可证（∃ E F, Excludes E F ∧ ¬ E） | 无 |
| `auditA_boundary` / `auditB_boundary` | 两条审计记录的 `unprovedBoundary`（Prop）可证 | 无 |

## 多理论对比（IdeologyCompare）

| 定理 | 内容 | 公理面 |
|---|---|---|
| `audits_same_kind_structure` | 两条记录的五层标签序列一致 | 无 |
| `auditA_one_theorem_claim` / `auditB_one_theorem_claim` | 各恰有一条定理类主张 | 无 |
| `audits_one_proofBearing_claim` | 承担证明义务的主张各恰一条 | propext |
| `audits_one_valueAxiom_each` | 各只挂一条价值公理 | 无 |
| `comparison_no_joint` | 两边价值公理不可同取 | 无 |
| `comparison_conflict_symm` | 冲突对称（E→¬F 且 F→¬E） | 无 |
| `comparison_shared_bridge` | 共享桥同一：可反向读 | 无 |
| `comparisonAB_no_joint` | 标准对比：`¬ (E ∧ F)` | 无 |
| `only_A_consistent` / `only_B_consistent` / `neither_consistent` | 只 A／只 B／都不取，三种均可共存 | 无 |
| `verdict_trichotomy` | 三种共存 + 第四种（都取）不可能 | 无 |
| `bridge_alone_decides_nothing` | 桥本身不裁决任何一条公理 | 无 |
| `comparison_conclusion_is_theorem` | 对比结论 `¬(E∧F)` 属定理类，承担证明义务 | propext |
| `comparison_rhetoric_not_proofBearing` | 两边都有的口号不承担证明义务 | propext |

## 翻译保真（IdeologyFidelity）

| 定理 | 内容 | 公理面 |
|---|---|---|
| `faithful_id` | 恒等翻译保真 | 无 |
| `faithful_comp` | 两段保真，复合也保真 | 无 |
| `faithful_equiv_iff` | 保真双向保持语义等值 | 无 |
| `faithful_preserves_entails` | 源里 Γ 推出 φ，目标里 τΓ 推出 τφ | propext, Quot.sound |
| `faithful_reflects_entails` | 反过来也成立（同一套世界） | propext, Quot.sound |
| `faithful_entails_singleton_iff` | 单句推论双向保持 | propext, Quot.sound |
| `faithful_injective_up_to_equiv` | 翻译撞车则源语句等值（等值意义下单射） | propext |
| `const_true_not_faithful` | 恒真翻译不保真（源里有一句在某个世界为假即可） | 无 |
| `same_target_different_fidelity` | 内核只看目标命题：同一句目标命题，一个翻译保真、另一个不保真 | 无 |
| `fidelity_not_syntactic` | 保真不是句法性质：同一句法映射，换一套源语义就不保真 | 无 |
| `entails_preservation_requires_faithfulness` | 「推论保持」的前提是保真，没有保真就不成立 | 无 |

## 一条链（IdeologyPipeline）

| 定理 | 内容 | 公理面 |
|---|---|---|
| `mem_proofObligations_iff` | 证明义务清单恰是「拆解结果里标签为定理」的句子 | propext |
| `proofObligations_subset` / `proofObligations_all_theorem` | 清单是子集，且只含定理类 | propext |
| `proofObligations_length_le` | 清单不比拆解结果更长 | propext |
| `report_obligations_subset` / `report_obligations_all_theorem` / `report_parsed_length` | 产物的三条性质 | propext, Classical.choice, Quot.sound |
| `pipeline_summary` | 四站合一：拆解只放行定理类；共享桥下两公理不可同取；推论跨语言靠保真 | propext, Classical.choice, Quot.sound |
| `chain_breaks_without_faithful` | 抽掉保真假设，推论保持不成立 | 无 |
| `ledger_has_proved_and_assumed` / `ledger_counts` | 台账里已证 3、条件句 1、假设 3 | 无 |
| `assumed_stations_are_not_proved` | 标成假设的站不承担证明义务 | 无 |

台账（`ledger`）：

| 站 | 状态 | 说明 |
|---|---|---|
| 五层拆解规则 | 已证 | 优先级、穷尽性、保序保长 |
| 证明义务清单 | 已证 | 恰为定理类句子 |
| 多理论冲突 | 已证 | 共享桥下两条价值公理不可同取 |
| 推论跨语言保持 | 条件句 | 前提是翻译保真 |
| 翻译保真 | 假设 | 内核证不了，须外部语义对照 |
| 分类在语义上正确 | 假设 | 句法规则只证规则性质 |
| 价值公理本身 | 假设 | 不裁决对错 |

## 转换下的保持（IdeologyPreserve）

底层一句：转换要有双向对应（`Cover`），目标可达性与不变量才跨得过去。全部 13 条零公理。

| 定理 | 内容 | 公理面 |
|---|---|---|
| `reach_map` / `reach_of_map` | 可达状态在 `Cover` 下双向对应 | 无 |
| `solvable_fwd` / `solvable_bwd` / `solvable_iff` | 目标可达性（承诺做得到）双向不变 | 无 |
| `invariant_iff` | 不变量若被映射保持且反映，两边同时成立 | 无 |
| `sim_not_enough` | 只有单向 `Sim` 不够：新系统多一条到目标的步，旧系统其实做不到 | 无 |
| `star_map` / `star_lift` | 多步可达在 `Cover` 下双向对应 | 无 |
| `canReachGoal_map` / `canReachGoal_lift` | 单状态的目标可达性双向保持 | 无 |
| `cover_same_class_canReach` | 映到同一抽象状态的两个状态，目标可达性一致 | 无 |
| `separable_not_merged` | 最小代价下界：可解与不可解的状态在任何正确抽象里必须分开 | 无 |

## 编译

```bash
LEAN_PATH=. lean -o IdeologyAudit.olean IdeologyAudit.lean
LEAN_PATH=. lean -o IdeologyParse.olean IdeologyParse.lean
LEAN_PATH=. lean -o IdeologyCompare.olean IdeologyCompare.lean
LEAN_PATH=. lean -o IdeologyFidelity.olean IdeologyFidelity.lean
LEAN_PATH=. lean -o IdeologyPipeline.olean IdeologyPipeline.lean
LEAN_PATH=. lean -o IdeologyPreserve.olean IdeologyPreserve.lean
LEAN_PATH=. lean IdeologyAudit_check.lean
```

## 后续方向

1. 线索词表扩充：目前五张词表是手工小样本，可按语料迭代（仍只证规则性质，不证语义正确）。
2. 多理论对比样例：目前只有 auditA / auditB 一对，可加第三、第四条理论，看冲突能否定位到更细的桥。
3. 外部对照接口：把台账里的「翻译保真」假设换成可检验的语义对照表。
4. 代价模型：给系统加预算格与每站消耗，回答「资源不足时先丢什么」；并把「存在性／表示性／可达性／可控性／可验证性之间的桥」逐座搭起来（目前只搭了可达性）。

## 推背图卦序结构（Tuibei）

`tuibei/Tuibei.lean` —— 纯 core Lean 4.36，零 sorry，无自造 `axiom`，公理面在 {propext, Quot.sound, Classical.choice} 内。三块：

1. 六十甲子：`(k % 10, k % 12)`，60 对两两不重，且恰好取尽同奇偶的干支对。
2. 六十四卦：六爻 = 6 位二进制；京房八宫卦序由翻爻掩码生成，64 卦两两不同、穷尽全部。
3. 推背图 60 象：通行（金批）本取八宫卦序前 60 卦，缺的恰是兑宫后四卦 蹇、谦、小过、归妹。

秘本（1911 石印本，存 60 图、59 象正文，第六十象正文叶佚）另立一块：

- 59 象卦名表 `miBen`；去重 51 卦；补位后 9 对重卦（蛊、剥、咸、震、艮、既济、损、坤、蹇）。
- 与通行本逐位比对：60 象中只有象 5（观）、象 60（咸）同位（`miBenFilled_vs_tongxing`）。
- 按语自认重卦只有象 4、象 9（`miBenSelfNote_all`）；第 5 象异文「臥地觀」/「風地觀」（`yiWen`）。
- 第 60 象（咸）据通行本末象补位，三元记「佚」，非秘本原字（`miBenFu`）。
- 三元分布 上 17 / 中 22 / 下 20；通行本前 60 用过而秘本未用的 13 卦见 `miBenUnused`，象号见 `miBenUnusedPos`（第 3–54 象）。
- 卦宫分布：每宫用卦数 `gongUsed_counts`（巽、兑 8 卦全用，乾只用 4 个）、未用卦数 `gongUnused_counts`、三元 × 卦宫计数 `yuanGong_shang/zhong/xia`。

`tuibei/miben_crosscheck.html` 是同一份数据的对勘表（60 行，可搜索，按重卦／同位／自注／补位筛选；后两节是未用 13 卦的象号与三元 × 卦宫分布）；`tuibei/fig60.png` 为第六十图扫描件（1911 石印本，澳大利亚国立大学图书馆藏，JSTOR 扫描，CC BY 4.0）。

编译：

```bash
lean tuibei/Tuibei.lean
```
