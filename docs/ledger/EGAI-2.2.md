# EGA I.2.2 プレシューマの射

[EGA I（IHÉS、1960 年版）](https://www.numdam.org/item/PMIHES_1960__4__5_0/) 第 I 章、印刷頁 98–100、PDF 通し頁 97–99。
[Lean モジュール](../../ProjectSinthome/EGAI/PreschemeMorphisms.lean)の名前空間は `ProjectSinthome.EGAI.PreschemeMorphisms`。
原典の合成 g ∘ f は Lean では `f ≫ g` と書きます。

| 原典 | 印刷頁 | Lean で検証した内容 |
| --- | --- | --- |
| I.2.2.1 | 98–99 | `isSchemeHom_iff_local` は環付き空間の射がスキームの射となる条件を各点の茎での局所性で特徴づける。`residueField_embedding` は剰余体の埋め込み κ(f(x)) → κ(x) と商写像との整合を示す。 |
| I.2.2.2 | 99 | `comp_stalkMap` は合成の茎上の写像が各射の茎上の写像の逆順の合成であることを示す。 |
| I.2.2.3 | 99 | `openInclusion_mono` は開部分スキームの包含が環付き空間とスキームの両方の圏でモノ射であることを示す。 |
| I.2.2.4 | 99 | `affineTargetEquiv` は任意の X とアフィンな S に対して Hom(X,S) と環準同型 Γ(S) → Γ(X) を同一視する。`affineTargetEquiv_apply` で順写像は大域切断への作用と確認した。S = Spec A に対する表示は `specTargetEquiv`。 |
| I.2.2.4.1 | 99 | `preimage_basicOpen` は φ に対応する射による D(a) の逆像が、切断 φ(a) の非消滅開集合であることを示す。 |
| I.2.2.5 | 99–100 | `moduleHomEquiv` は S = Spec A の場合に、原典 0.4.4.1 の f-射（直像への射 `F ⟶ f_*G`）と A 線形写像 Γ(S,F) → Γ(X,G) を対応させる。A の作用には `specTargetEquiv` で得た環準同型を使う。F の準連接性で十分で、G の準連接性は不要。一般のアフィン S からこの表示への移送は未実装。 |
| I.2.2.6 | 100 | 台空間上の `IsOpenMap`、`IsClosedMap`、`DenseRange`、`Function.Surjective` がそれぞれ開、閉、支配的、全射の条件。 |
| I.2.2.7(i) | 100 | 合成で保存される四条件は `open_comp`、`closed_comp`、`dominant_comp`、`surjective_comp`。 |
| I.2.2.7(ii)–(iii) | 100 | f が全射で g ∘ f が閉なら g が閉であることは `closed_of_surjective_comp`。合成が全射なら g が全射であることは `surjective_of_comp`。 |
| I.2.2.8 | 100 | 任意の開被覆への射の制限と大域的な条件との同値を `open_iff_restrict`、`closed_iff_restrict`、`surjective_iff_restrict`、`dominant_iff_restrict` でそれぞれ示す。 |

## 初稿からの修正

各初稿のコンパイル後に原文と照合し、画像で番号と数式を確認しました。
I.2.2.4 は Γ と Spec の随伴を使い、環準同型の向きと大域切断との整合を明示して、初稿にない式 I.2.2.4.1 を補いました。
I.2.2.5 は F を S 上、G を X 上の加群に戻し、随伴と準連接層の復元を使いました。
I.2.2.7 は既存の位相的な述語を使い、(ii) で Y の閉集合の逆像を取る写像を f に修正しました。
I.2.2.8 の初稿が仮定した局所判定を、個別の位相的な判定と制限射の台写像から導きました。
