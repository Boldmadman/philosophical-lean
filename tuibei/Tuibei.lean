import Init

/-!
# 推背图结构形式化（纯 core Lean 4.36）

三块：
1. 六十甲子：天干 10 × 地支 12 同奇偶配，得 60 对，两两不重且恰好取尽。
2. 六十四卦：六爻 = 6 位二进制；京房八宫卦序由「翻爻掩码」生成，64 卦两两不同、穷尽全部。
3. 推背图 60 象：通行（金批）本取八宫卦序前 60 卦，缺的恰是兑宫后四卦 蹇谦小过归妹。
-/

namespace Tuibei

/-- 天干（序 0..9） -/
def gan : List String := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]
/-- 地支（序 0..11） -/
def zhi : List String := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]

/-- 六十甲子：第 k 个为 (k % 10, k % 12)，k < 60 -/
def jiazi : List (Nat × Nat) := (List.range 60).map (fun k => (k % 10, k % 12))

theorem jiazi_length : jiazi.length = 60 := by decide
theorem jiazi_nodup : jiazi.Nodup := by decide

/-- 干支只配同奇偶：同奇偶的 (干, 支) 全部 60 对都被取到 -/
theorem jiazi_complete :
    ∀ i : Fin 10, ∀ j : Fin 12, ((i : Nat) + (j : Nat)) % 2 = 0 →
      (((i : Nat), (j : Nat)) ∈ jiazi) := by decide

/-- 六十甲子序号互不重复（k ↦ (k%10, k%12) 在 0..59 上单射） -/
theorem jiazi_injective :
    ∀ a < 60, ∀ b < 60, (a % 10, a % 12) = (b % 10, b % 12) → a = b := by decide

/-- 八卦：3 位二进制，bit0 = 初爻 -/
def gua8 : List String := ["坤","震","坎","兑","艮","离","巽","乾"]

/-- 六爻：bit0 = 初爻 … bit5 = 上爻；下卦 = bits0-2，上卦 = bits3-5 -/
def lower (h : Nat) : Nat := h % 8
def upper (h : Nat) : Nat := h / 8

/-- 京房八宫：相对本宫（纯卦）翻爻的掩码
本宫 0；一世 1；二世 3；三世 7；四世 15；五世 31；游魂 23（四爻翻回）；归魂 16（内卦复原） -/
def gongMask : List Nat := [0, 1, 3, 7, 15, 31, 23, 16]

/-- 八宫次序：乾 坎 艮 震 巽 离 坤 兑（对应 gua8 的下标 7 2 4 1 6 5 0 3） -/
def palaceOrder : List Nat := [7, 2, 4, 1, 6, 5, 0, 3]

/-- 八宫卦序 64 卦：第 (8·p + w) 个 = 第 p 宫本宫卦 异或 第 w 个掩码 -/
def baGong : List Nat :=
  palaceOrder.flatMap (fun g => gongMask.map (fun m => (g * 9) ^^^ m))

theorem baGong_length : baGong.length = 64 := by decide
theorem baGong_nodup : baGong.Nodup := by decide
/-- 八宫卦序恰好穷尽 64 卦 -/
theorem baGong_all : ∀ h < 64, h ∈ baGong := by decide

/-- 八宫卦名（与 baGong 同序，展示用数据） -/
def baGongNames : List String :=
  [ "乾","姤","遁","否","观","剥","晋","大有",
    "坎","节","屯","既济","革","丰","明夷","师",
    "艮","贲","大畜","损","睽","履","中孚","渐",
    "震","豫","解","恒","升","井","大过","随",
    "巽","小畜","家人","益","无妄","噬嗑","颐","蛊",
    "离","旅","鼎","未济","蒙","涣","讼","同人",
    "坤","复","临","泰","大壮","夬","需","比",
    "兑","困","萃","咸","蹇","谦","小过","归妹" ]

theorem baGongNames_length : baGongNames.length = 64 := by decide

/-- 推背图通行本（金批本）60 象的卦 = 八宫卦序前 60 -/
def tuibeiGua : List Nat := baGong.take 60

theorem tuibeiGua_length : tuibeiGua.length = 60 := by decide
/-- 60 象的卦两两不同 -/
theorem tuibeiGua_nodup : tuibeiGua.Nodup := by decide
/-- 60 象没用到的那 4 卦 = 兑宫后四卦 -/
theorem tuibeiGua_missing : baGongNames.drop 60 = ["蹇","谦","小过","归妹"] := by decide

/-- 第 1 象为乾（63 = 乾上乾下），第 60 象为咸 -/
theorem tuibei_first : tuibeiGua[0]? = some 63 := by decide
theorem tuibei_last : tuibeiGua[59]? = some 28 := by decide

/-- 传本象数：60 象、64 象、67 象三个系统 -/
def versions : List Nat := [60, 64, 67]


/-! ## 四、秘本（1911 石印本）60 象卦名录入

数据来源：ANU/JSTOR 扫描本（CC BY 4.0）。全本存 60 图，正文存 59 象，
第六十象正文叶佚（末叶仅存「第六十圖」），故下表止于第五十九象。
录入项：象号、三元甲子、卦名（原字转通行简体）。
-/

/-- 秘本 59 象：象号、三元、卦名 -/
def miBen : List (Nat × String × String) := [
  (1, "上元", "革"),
  (2, "中元", "豫"),
  (3, "中元", "蛊"),
  (4, "中元", "蛊"),
  (5, "中元", "观"),
  (6, "下元", "噬嗑"),
  (7, "上元", "贲"),
  (8, "中元", "剥"),
  (9, "中元", "剥"),
  (10, "中元", "无妄"),
  (11, "中元", "大畜"),
  (12, "下元", "颐"),
  (13, "上元", "大过"),
  (14, "中元", "中孚"),
  (15, "下元", "小过"),
  (16, "中元", "恒"),
  (17, "上元", "咸"),
  (18, "下元", "乾"),
  (19, "上元", "大壮"),
  (20, "中元", "睽"),
  (21, "中元", "屯"),
  (22, "下元", "比"),
  (23, "上元", "蒙"),
  (24, "上元", "需"),
  (25, "下元", "小畜"),
  (26, "中元", "履"),
  (27, "下元", "泰"),
  (28, "上元", "姤"),
  (29, "中元", "萃"),
  (30, "上元", "升"),
  (31, "下元", "震"),
  (32, "中元", "谦"),
  (33, "下元", "井"),
  (34, "上元", "困"),
  (35, "中元", "鼎"),
  (36, "下元", "震"),
  (37, "上元", "艮"),
  (38, "上元", "艮"),
  (39, "下元", "归妹"),
  (40, "上元", "丰"),
  (41, "中元", "复"),
  (42, "下元", "巽"),
  (43, "上元", "兑"),
  (44, "中元", "涣"),
  (45, "下元", "节"),
  (46, "上元", "坎"),
  (47, "中元", "离"),
  (48, "下元", "既济"),
  (49, "上元", "既济"),
  (50, "中元", "损"),
  (51, "上元", "损"),
  (52, "下元", "益"),
  (53, "下元", "坤"),
  (54, "下元", "坤"),
  (55, "中元", "明夷"),
  (56, "下元", "家人"),
  (57, "中元", "讼"),
  (58, "下元", "蹇"),
  (59, "下元", "蹇")
]

theorem miBen_length : miBen.length = 59 := by decide

/-- 秘本卦名序列（59 项） -/
def miBenGua : List String := miBen.map (fun t => t.2.2)

theorem miBenGua_length : miBenGua.length = 59 := by decide

/-- 去重后只剩 51 卦：59 象里有 8 对重卦 -/
theorem miBen_distinct : miBenGua.eraseDups.length = 51 := by decide

/-- 八对重卦（同卦异象）：蛊 3-4、剥 8-9、震 31-36、艮 37-38、既济 48-49、损 50-51、坤 53-54、蹇 58-59 -/
theorem miBen_pairs :
    miBenGua[2]? = miBenGua[3]? ∧ miBenGua[7]? = miBenGua[8]? ∧
    miBenGua[30]? = miBenGua[35]? ∧ miBenGua[36]? = miBenGua[37]? ∧
    miBenGua[47]? = miBenGua[48]? ∧ miBenGua[49]? = miBenGua[50]? ∧
    miBenGua[52]? = miBenGua[53]? ∧ miBenGua[57]? = miBenGua[58]? := by decide

/-- 通行本缺的四卦（蹇 谦 小过 归妹），秘本全部出现 -/
theorem miBen_has_tongxing_missing :
    "蹇" ∈ miBenGua ∧ "谦" ∈ miBenGua ∧ "小过" ∈ miBenGua ∧ "归妹" ∈ miBenGua := by decide

/-- 八纯卦（乾坤震巽坎离艮兑）在秘本中全部出现 -/
theorem miBen_has_all_pure :
    "乾" ∈ miBenGua ∧ "坤" ∈ miBenGua ∧ "震" ∈ miBenGua ∧ "巽" ∈ miBenGua ∧
    "坎" ∈ miBenGua ∧ "离" ∈ miBenGua ∧ "艮" ∈ miBenGua ∧ "兑" ∈ miBenGua := by decide

/-- 取第 i 项（越界为 none） -/
def atStr : List String → Nat → Option String
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: t, n + 1 => atStr t n

/-- 与通行本（八宫序前 60）逐位比对：59 象中只有第 5 象同位（观），其余全异 -/
theorem miBen_vs_tongxing :
    ∀ i < 59, (atStr miBenGua i == atStr baGongNames i) = true → i = 4 := by decide

theorem miBen_pos5_same : (atStr miBenGua 4 == atStr baGongNames 4) = true := by decide

/-- 通行本前 60 象有、秘本未用的卦（13 个） -/
def miBenUnused : List String :=
  (baGongNames.take 60).filter (fun g => !miBenGua.contains g)

theorem miBen_unused_count : miBenUnused.length = 13 := by decide

/-- 三元分布：中元 22、下元 20、上元 17 -/
theorem miBen_yuan :
    (miBen.filter (fun t => t.2.1 = "上元")).length = 17 ∧
    (miBen.filter (fun t => t.2.1 = "中元")).length = 22 ∧
    (miBen.filter (fun t => t.2.1 = "下元")).length = 20 := by decide

/-- 秘本自注承认重卦：象 9 按语「按此象元并卦俱與前同」、象 4 按语「按此象與上同元同卦者」 -/
def miBenSelfNote : List Nat := [4, 9]

theorem miBenSelfNote_length : miBenSelfNote.length = 2 := by decide

/-- 第六十象补位：秘本正文叶佚（存「第六十圖」两人并立蕉叶图，无占辞），
    卦名据通行本（金批本）末象补位 = 咸；三元无据，记作「佚」。此条非秘本原字。 -/
def miBenFu : Nat × String × String := (60, "佚", "咸")

/-- 59 象正文 + 第六十象补位 = 60 象表 -/
def miBenFilled : List (Nat × String × String) := miBen ++ [miBenFu]

theorem miBenFilled_length : miBenFilled.length = 60 := by decide

/-- 补位后的卦名序列（60 项） -/
def miBenFilledGua : List String := miBenFilled.map (fun t => t.2.2)

/-- 补位后去重仍为 51 卦：咸（17、60）并入原有 8 对重卦 -/
theorem miBenFilled_distinct : miBenFilledGua.eraseDups.length = 51 := by decide

/-- 补位后重卦对增为 9 对：新增 咸 17/60（索引 16、59） -/
theorem miBenFilled_pairs :
    miBenFilledGua[2]? = miBenFilledGua[3]? ∧ miBenFilledGua[7]? = miBenFilledGua[8]? ∧
    miBenFilledGua[16]? = miBenFilledGua[59]? ∧
    miBenFilledGua[30]? = miBenFilledGua[35]? ∧ miBenFilledGua[36]? = miBenFilledGua[37]? ∧
    miBenFilledGua[47]? = miBenFilledGua[48]? ∧ miBenFilledGua[49]? = miBenFilledGua[50]? ∧
    miBenFilledGua[52]? = miBenFilledGua[53]? ∧ miBenFilledGua[57]? = miBenFilledGua[58]? := by decide

/-- 补位后与通行本（八宫序前 60）逐位比对：只有第 5 象（观）与第 60 象（咸）同位 -/
theorem miBenFilled_vs_tongxing :
    ∀ i < 60, (atStr miBenFilledGua i == atStr baGongNames i) = true → i = 4 ∨ i = 59 := by decide

theorem miBenFilled_pos5_pos60_same :
    (atStr miBenFilledGua 4 == atStr baGongNames 4) = true ∧
    (atStr miBenFilledGua 59 == atStr baGongNames 59) = true := by decide

/-- 补位条目在表尾（第 60 象），且象号为 60 -/
theorem miBenFu_is_last :
    miBenFilled[59]? = some (60, "佚", "咸") := by decide

/-- 异文：第 5 象秘本原文作「中元甲子臥地觀卦」，通行本作「風地觀」 -/
def yiWen : List (Nat × String × String) := [(5, "臥地觀", "风地观")]

theorem yiWen_length : yiWen.length = 1 := by decide

/-- 自注只在 2 处（象 4、象 9）；9 对重卦里另有 7 对按语未自注 -/
theorem miBenSelfNote_all : miBenSelfNote.all (fun n => n == 4 || n == 9) = true := by decide

theorem miBenSelfNote_lt_pairs : miBenSelfNote.length < 9 := by decide

/-- 八宫名（与 baGongNames 的 8 段对齐：每宫 8 卦） -/
def gongNames : List String := ["乾","坎","艮","震","巽","离","坤","兑"]

/-- 卦（或宫名）所属宫的下标 0..7：在 baGongNames 里的位置除以 8 -/
def gongOf (g : String) : Nat := baGongNames.idxOf g / 8

/-- 未用 13 卦在通行本里的象号（按通行本序） -/
def miBenUnusedPos : List (Nat × String) :=
  [(3, "遁"), (4, "否"), (7, "晋"), (8, "大有"), (16, "师"), (24, "渐"),
   (27, "解"), (32, "随"), (42, "旅"), (44, "未济"), (48, "同人"), (51, "临"), (54, "夬")]

theorem miBenUnusedPos_length : miBenUnusedPos.length = 13 := by decide

/-- 这 13 条就是 miBenUnused，顺序一致 -/
theorem miBenUnusedPos_eq : miBenUnusedPos.map (fun t => t.2) = miBenUnused := by decide

/-- 第 k 宫被秘本用到的卦数（去重 51 卦） -/
def gongUsed (k : Nat) : Nat :=
  (miBenGua.eraseDups.filter (fun x => gongOf x == k)).length

/-- 第 k 宫没被用到的卦数 -/
def gongUnused (k : Nat) : Nat := 8 - gongUsed k

def gongUsedList : List Nat := (List.range 8).map gongUsed
def gongUnusedList : List Nat := (List.range 8).map gongUnused

/-- 每宫用卦数：巽、兑两宫 8 卦全用，乾宫只用 4 卦 -/
theorem gongUsed_counts : gongUsedList = [4, 7, 7, 6, 8, 5, 6, 8] := by decide

/-- 每宫未用卦数：乾 4、离 3、震 2、坤 2、坎 1、艮 1，巽兑 0；合计 13 -/
theorem gongUnused_counts : gongUnusedList = [4, 1, 1, 2, 0, 3, 2, 0] := by decide

/-- 第 k 宫第 y 元的象数（第 60 象三元佚，不计） -/
def yuanGong (y : String) (k : Nat) : Nat :=
  (miBen.filter (fun t => t.2.1 == y && gongOf t.2.2 == k)).length

def yuanGongList (y : String) : List Nat := (List.range 8).map (yuanGong y)

theorem yuanGong_shang : yuanGongList "上元" = [1, 4, 4, 2, 0, 1, 2, 3] := by decide
theorem yuanGong_zhong : yuanGongList "中元" = [3, 2, 5, 2, 3, 4, 1, 2] := by decide
theorem yuanGong_xia : yuanGongList "下元" = [1, 2, 0, 3, 6, 0, 4, 4] := by decide

theorem yuanGong_sum :
    (yuanGongList "上元").foldr (· + ·) 0 = 17 ∧
    (yuanGongList "中元").foldr (· + ·) 0 = 22 ∧
    (yuanGongList "下元").foldr (· + ·) 0 = 20 := by decide

end Tuibei


#print axioms Tuibei.jiazi_nodup
#print axioms Tuibei.jiazi_complete
#print axioms Tuibei.jiazi_injective
#print axioms Tuibei.baGong_nodup
#print axioms Tuibei.baGong_all
#print axioms Tuibei.tuibeiGua_nodup
#print axioms Tuibei.tuibeiGua_missing
#print axioms Tuibei.miBen_distinct
#print axioms Tuibei.miBen_pairs
#print axioms Tuibei.miBen_has_tongxing_missing
#print axioms Tuibei.miBen_vs_tongxing
#print axioms Tuibei.miBen_unused_count
#print axioms Tuibei.miBen_yuan
#print axioms Tuibei.miBenFilled_distinct
#print axioms Tuibei.miBenFilled_pairs
#print axioms Tuibei.miBenFilled_vs_tongxing
#print axioms Tuibei.miBenFu_is_last
#print axioms Tuibei.yiWen_length
#print axioms Tuibei.miBenSelfNote_all
#print axioms Tuibei.miBenUnusedPos_eq
#print axioms Tuibei.gongUsed_counts
#print axioms Tuibei.gongUnused_counts
#print axioms Tuibei.yuanGong_shang
#print axioms Tuibei.yuanGong_zhong
#print axioms Tuibei.yuanGong_xia
#print axioms Tuibei.yuanGong_sum
