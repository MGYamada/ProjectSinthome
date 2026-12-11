# EGA I.1.4–1.7 原典台帳

EGA I（IHÉS、1960 年版）、第 I 章、印刷頁 90–97、PDF 通し頁 89–96。初稿は `gpt-6-luna` がフランス語原典から作成しました。依存バージョンと用語の対応は前半の台帳に記載しています。 [Numdam の原典](https://www.numdam.org/item/PMIHES_1960__4__5_0/) · [I.1.1–1.3 の台帳](EGAI-1.1-1.3.md)

## I.1.4 準連接層

| 原典 | 頁 | 照合した部分と残作業 |
| --- | --- | --- |
| I.1.4.1 | 90–92 | アフィンスペクトル全体では `AlgebraicGeometry.tildeEquiv` が加群と準連接層の同値を与え、`isQuasicoherent_iff_isIso_fromTildeΓ` および `isIso_fromTildeΓ_iff_isLocalizing` が切断の局所化を特徴づける。任意の準コンパクト開集合での四条件の同値は作業中。 |
| I.1.4.1.1 | 91 | 有限個の基本開集合で被覆したとき、切断の延長と冪で消滅する条件を貼り合わせる。有限被覆からの延長は `finiteOpenCover_exists_pow_smul_lift`、消滅は `finiteOpenCover_pow_smul_eq_zero`。各開集合と各重なりでの局所化から被覆全体での局所化を得る定理は `isLocalizedModule_of_finiteOpenCover`。 |
| I.1.4.2 | 92 | 準コンパクト開集合上の準連接層をアフィンスペクトル全体に延長する。任意の準コンパクト開埋め込みの直像の準連接性が残る。 |
| I.1.4.3 | 92 | 準連接代数とその上の準連接加群について、環と加群の対応を比較する。未検証。 |

## I.1.5 連接層

| 原典 | 頁 | 照合した部分と残作業 |
| --- | --- | --- |
| I.1.5.1 | 92–93 | Noetherian 環上では `Module.finitePresentation_iff_finite` により有限型加群と有限表示加群が一致する。アフィン全体で有限加群から有限大域表示を作る定理は `exists_finite_presentation_tilde`、逆は `moduleFinite_of_tilde_presentation`。局所有限表示は `tilde_isFinitePresentation`。任意の開集合上で三条件が同値になることは作業中。 |
| I.1.5.2 | 93 | `structureSheaf_isFinitePresentation` は構造層の局所有限表示を示す。`kernel_free_tilde_finiteGeneratingSections` はアフィン全体で有限自由層からの射の核が有限個の大域切断で生成されることを示す。任意の開集合上での連接性との比較が残る。PDF画像で番号を確認した。 |
| I.1.5.3 | 93 | 任意の開集合上の連接層は、全空間上の連接層の制限として得られる。I.1.5.1 の延長と有限生成の比較が残る。 |
| I.1.5.4 | 93 | 準連接層は連接部分層の帰納極限。アフィン全体での対応は `tildeEquiv` と `tilde.adjunction`。有限部分加群の系との比較は作業中。 |

## I.1.6 アフィンスペクトル上の準連接層の関手性

[Lean モジュール](../../ProjectSinthome/EGAI/QuasicoherentFunctoriality.lean)の宣言は `ProjectSinthome.EGAI.QuasicoherentFunctoriality` にあります。

| 原典 | 頁 | 照合した部分と残作業 |
| --- | --- | --- |
| I.1.6.1 | 93–94 | 構造層の標準写像は mathlib の `Spec.sheafedSpaceMap`。基本開集合上では `StructureSheaf.comap_basicOpen` による局所化の写像で、茎では `Scheme.localRingHom_comp_stalkIso`。基本開集合の逆像は I.1.2.2。 |
| I.1.6.2 | 94 | 局所化写像の像への同相は I.1.2.6。茎の同型は `AlgebraicGeometry.isIso_specMap_stalkMap_localization`。誘導層の標準同型は `localizationStructureSheafIso`。 |
| I.1.6.3 | 94–95 | `globalSectionsPushforwardNatIso` は直像の大域切断をスカラー制限と比較する。`tildeRestrictScalarsIso` は付随層と直像の標準自然同型。代数およびその加群での比較が残る。 |
| I.1.6.4 | 95 | 準連接層の完全列に対する直像の完全性は `pushforward_exact_of_isQuasicoherent`。 |
| I.1.6.5 | 95 | `tildePullbackIso` はスカラー拡大の付随層と逆像の自然同型を、二つの左随伴の一意性から与える。原典の局所表示および代数構造との比較が残る。 |
| I.1.6.6 | 95 | 逆像の大域切断で元の切断の像が生成することは、I.1.6.5 の比較に加え、スカラー拡大を単位の像が生成することは `span_extension_unit`。 |
| I.1.6.7 | 95–96 | スカラー拡大と制限の随伴の単位と余単位を層の随伴と比較する。加群における単位の式は `ModuleCat.extendRestrictScalarsAdj_unit_app_apply`、余単位の式は `extension_counit_tmul`。層の単位・余単位との比較が残る。 |
| I.1.6.8 | 96 | 有限表示を仮定した内部 Hom の標準写像の比較。加群における純テンソルの式は `homBaseChange_tmul`。有限表示を仮定として保持した。内部 Hom 層との比較が残る。 |
| I.1.6.9 | 96 | 拡大イデアルの作用とスカラー制限は `extendedIdeal_smul_eq_restrict`、商加群は `moduleQuotientBaseChange`、商代数とその代表元の式は `affineQuotientBaseChange` と `affineQuotientBaseChange_symm_tmul_one`。これらを層の標準写像と比較する作業が残る。PDF画像で番号を確認した。 |
| I.1.6.10 | 96 | 環準同型の合成に対し、環付き空間としての Spec は反変。`AlgebraicGeometry.Spec.sheafedSpaceMap_comp`。 |

## I.1.7 アフィンスキームの射

[Lean モジュール](../../ProjectSinthome/EGAI/AffineMorphisms.lean)の宣言は `ProjectSinthome.EGAI.AffineMorphisms` にあります。

| 原典 | 頁 | 照合した定義と主張 |
| --- | --- | --- |
| I.1.7.1 | 96 | `isAffine_iff_ringedSpaceIsoSpec` は、mathlib の `IsAffine` と環付き空間として `Spec A` に同型である条件を同値にする。対応する環の大域切断による表示は `Scheme.ΓSpecIso`。 |
| I.1.7.2 | 96 | 環準同型に対応する標準射は `Spec.map`。大域切断上の写像から元の環準同型を回収する式は `Spec.preimage_map`。 |
| I.1.7.3 | 96–97 | `rawAffineHom_is_canonical_iff_stalkMaps_local` は、環付き空間の射が大域切断から来る標準射であることと、すべての茎の写像が局所環の射であることを同値にする。 |
| I.1.7.4 | 97 | `affineHomEquiv` はアフィンスキームの射を大域切断上の環準同型と反変に対応させる。圏の反変同値は `AffineScheme.equivCommRingCat`。 |
| I.1.7.5 | 97 | `mono_ringedSpaceMap_spec_of_surjective` は、全射な環準同型が環付き空間の圏で単射を誘導することを示す。 |
