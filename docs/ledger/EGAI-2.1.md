# EGA I.2.1 プレシューマ

[EGA I（IHÉS、1960 年版）](https://www.numdam.org/item/PMIHES_1960__4__5_0/) 第 I 章、印刷頁 97–98、PDF 通し頁 96–97。
[Lean モジュール](../../ProjectSinthome/EGAI/Prescheme.lean)の名前空間は `ProjectSinthome.EGAI.Prescheme`。
原典の *préschéma* は mathlib の `Scheme` に対応し、分離性は仮定しません。

## 命題と証明

| 原典 | 印刷頁 | Lean で検証した内容 |
| --- | --- | --- |
| I.2.1.3 | 98 | `exists_affine_basicOpen_subset` は点を含む開集合 V と任意のアフィン近傍 W に対し、その点を含み V ∩ W に入るアフィン基本開集合 D(f) を W の切断 f から得る。これを用いて `affineOpens_isBasis` がアフィン開集合の開基性を示す。 |
| I.2.1.4 | 98 | `underlying_t0` は台空間のコルモゴロフ性（T₀）を示す。 |
| I.2.1.5 | 98 | `existsUnique_genericPoint` は既約閉集合の生成点の存在と一意性を示す。`pointClosureEquiv` は点と既約閉集合の全単射で、順写像が一点の閉包であることを `pointClosureEquiv_apply`、逆写像が生成点を返すことを `isGenericPoint_pointClosureEquiv_symm` で確認した。 |
| I.2.1.7 | 98 | `openSubscheme_ringedSpace` は任意の開集合 U に対して、`U.toScheme` の環付き空間が元の環付き空間の U への制限に等しいことを示す。 |

## 定義との対応

- I.2.1.1–2（97 頁）に対し、`isAffineOpen_iff_ringedSpaceIsoSpec` は [I.1.7.1](EGAI-1.4-1.7.md#i17-アフィンスキームの射) を制限した環付き空間に適用する。`exists_affine_neighbourhood` はスキームの各点でアフィン開近傍を与える。
- I.2.1.6（98 頁）の既約閉集合に沿う局所環は `localRingAlong`。任意の生成点の茎との一致は `localRingAlong_eq_stalk`。全空間が既約なら `localRingAlong_univ` は有理関数環を mathlib の `Scheme.functionField` と同定する。体であることは主張しない。
- I.2.1.8（98 頁）の既約性・連結性は台空間の `IrreducibleSpace`・`ConnectedSpace` に対応する。`integral_iff` で整性が既約性と被約性の連言に同値であることを確認した。`LocallyIntegral` は各点に整な開近傍が存在する条件。さらに `locallyIntegral_iff_affine` でその近傍をアフィンに取れることを示した。

## 初稿からの修正

各命題の初稿を Lean で検査した後に原典の画像と照合しました。
I.2.1.3 の未定義の層と仮の証明を、制限スキームと基本開集合を用いた証明に置き換えました。
I.2.1.4 は `T0Space` のインスタンスを提供するモジュールを修正しました。
I.2.1.5 は全単射の終域を `IrreducibleCloseds X` に限定しました。
I.2.1.7 は一般の開部分集合がアフィンになるという初稿の誤った説明を除き、構造層を含む制限の等式を検証しました。
I.2.1.8 は局所整性の条件に点が近傍に属することを明記し、誘導スキームに既存の `IsIntegral` を適用しました。
