# EGA I.1.1–1.3 原典台帳

Alexander Grothendieck と Jean Dieudonné『Éléments de géométrie algébrique I. Le langage des schémas』(1960)、第 I 章、印刷頁 80–90、PDF 通し頁 79–89。ローカルの `ega/EGAI.pdf` の SHA-256 は `78d209f1d58e53f679944f336eaca5ac73f68bd811b1fbe6e655e1d4270bbb2d`。 [Numdam の原典](https://www.numdam.org/item/PMIHES_1960__4__5_0/)

Lean v4.35.0、mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`。フランス語からの初稿は `gpt-6-luna` が節ごとに作成しました。

原典の *préschéma* は `Scheme`、*schéma* は分離的スキームとして読みます。後者の絶対的な分離性には `X.IsSeparated`、基底 `S` への構造射の分離性には `IsSeparated (f : X ⟶ S)` を使います。原典の項目番号は 1960 年版に従います。 [EGA I.5.4.1](https://www.numdam.org/item/PMIHES_1960__4__5_0/) · [mathlib の分離性](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/Morphisms/Separated.html)

「照合済み」は、原典と Lean の仮定・結論を照合した項目です。「一部」は、同じ番号に含まれる未検証の主張を併記します。「未着手」には証明状況を記録します。表の頁は印刷頁です。

## I.1.1 素スペクトル

[Lean モジュール](../../ProjectSinthome/EGAI/PrimeSpectrum.lean)の宣言は `ProjectSinthome.EGAI.PrimeSpectrum` にあります。

| 原典 | 頁 | 主張と対応する宣言 | 状況 |
| --- | --- | --- | --- |
| I.1.1.1 | 80 | 点と空スペクトルは `PrimeSpectrum` と `PrimeSpectrum.isEmpty_iff_subsingleton`。局所環、剰余体、加群の局所化は `Localization.AtPrime`、`Ideal.ResidueField`、`LocalizedModule`。評価が消える条件は `Ideal.ker_algebraMap_residueField`、剰余体の分数体としての同定は `IsFractionRing` のインスタンス、根基の式は `radical_span_eq_iInf`。加群の局所化のテンソル積表示は `LocalizedModule.equivTensorProduct`。 | 照合済み |
| I.1.1.2 | 80 | 零点集合の 0・1、反単調性、任意和集合、点ごとの積、根基の式。`PrimeSpectrum.zeroLocus_singleton_zero`、`zeroLocus_singleton_one`、`zeroLocus_anti_mono`、`zeroLocus_iUnion`、`zeroLocus_radical` と `zeroLocus_setMul`。閉集合の定義は `PrimeSpectrum.isClosed_iff_zeroLocus`。 | 照合済み |
| I.1.1.3 | 81 | 消滅イデアルの定義、反単調性、和集合、単点。`PrimeSpectrum.vanishingIdeal`、`vanishingIdeal_anti_mono`、`vanishingIdeal_iUnion`、`vanishingIdeal_singleton`。 | 照合済み |
| I.1.1.4 | 81 | 根基と位相的閉包を得る二つの合成。`radical_span_eq_iInf` と `PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure`。 | 照合済み |
| I.1.1.5 | 81 | 閉集合と根基イデアルの反変対応。`PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal`、`isRadical_vanishingIdeal`、`vanishingIdeal_zeroLocus_eq_radical`、`zeroLocus_vanishingIdeal_eq_closure`、`vanishingIdeal_union`。任意の閉集合の共通部分には `vanishingIdeal_iInter_closed`。 | 照合済み |
| I.1.1.6 | 81 | Noetherian 環の素スペクトルは Noetherian 空間。`Mathlib.RingTheory.Spectrum.Prime.Noetherian` のインスタンス。 | 系と二つの例は照合済み。付値環の例は値の像が Archimedean かつ稠密順序であるという仮定のもとで `valuationSubring_not_noetherian`、`existsUnique_nonzero_prime`、`valuationRing_primeSpectrum_noetherian`。連続実関数環の例は `range_evalPrime`、`evalPrime_inducing`、`spec_not_noetherian`。 |
| I.1.1.7 | 81 | 一点の閉包はその素イデアルを含む素イデアルの集合。閉点は極大イデアル。`PrimeSpectrum.closure_singleton` と `isClosed_singleton_iff_isMaximal`。 | 照合済み |
| I.1.1.8 | 81 | 素スペクトルは Kolmogorov 空間。`T0Space (PrimeSpectrum R)`。 | 照合済み |
| I.1.1.9 | 81 | `D(fg) = D(f) ∩ D(g)` は `PrimeSpectrum.basicOpen_mul`。等しい基本開集合の根基・極小素イデアルによる特徴づけは `basicOpen_eq_iff_radical_eq` と `basicOpen_eq_iff_minimalPrimes_eq`。 | 照合済み |
| I.1.1.10 | 82 | `D(f)` は開基をなし準コンパクト。`PrimeSpectrum.isTopologicalBasis_basic_opens`、`isCompact_basicOpen` と `CompactSpace (PrimeSpectrum R)`。 | 照合済み |
| I.1.1.11 | 82 | 商環のスペクトルと閉部分空間 `V(I)` の同相は `quotientZeroLocusHomeomorph`。 | 照合済み |
| I.1.1.12 | 82 | 冪零根基で割った環のスペクトルとの同相は `nilradicalQuotientHomeomorph`。 | 照合済み |
| I.1.1.13 | 82 | 素スペクトルが既約であることと被約環が整域であることの同値は `irreducibleSpace_iff_isDomain_quotient_nilradical`。 | 照合済み |
| I.1.1.14 | 82–83 | 既約閉集合と素イデアル、既約成分と極小素イデアル、一般点の対応は `PrimeSpectrum.vanishingIdeal_isClosed_isIrreducible`、`minimalPrimes.equivIrreducibleComponents`、`PrimeSpectrum.pointsEquivIrreducibleCloseds`。 | 照合済み |
| I.1.1.15 | 83 | Jacobson 根基に含まれるイデアルの零点集合の開近傍は全空間。`only_open_neighborhood_of_zeroLocus_jacobson`。 | 照合済み |

## I.1.2 素スペクトルの関手性

[Lean モジュール](../../ProjectSinthome/EGAI/SpectrumFunctor.lean)の宣言も `ProjectSinthome.EGAI.PrimeSpectrum` にあります。

| 原典 | 頁 | 主張と対応する宣言 | 状況 |
| --- | --- | --- | --- |
| I.1.2.1 | 83 | 素イデアルの縮約は `PrimeSpectrum.comap`。剰余体への標準射と評価の式は `residueFieldMap` と `residueFieldMap_algebraMap`。体準同型の単射性は `RingHom.injective`。 | 照合済み |
| I.1.2.2 | 83 | 零点集合と基本開集合の逆像、および像の閉包。`PrimeSpectrum.preimage_comap_zeroLocus`、`preimage_basicOpen`、`PrimeSpectrum.closure_image_comap_zeroLocus`。 | 照合済み。画像上で (1.2.2.2) の `D` と (1.2.2.3) の閉包線を確認。 |
| I.1.2.3 | 83 | 誘導写像は連続で反変に合成。`PrimeSpectrum.continuous_comap`、`PrimeSpectrum.comap_comp_apply`、`AlgebraicGeometry.Spec.toTop`。 | 照合済み |
| I.1.2.4 | 84 | 環の全要素が像の元の単元倍なら、誘導写像は像への同相。`isEmbedding_comap_of_unit_mul` と `Topology.IsEmbedding.toHomeomorph`。 | 照合済み。全射を仮定しない。 |
| I.1.2.5 | 84 | 商写像が誘導する閉部分空間への写像。I.1.1.11 の `quotientZeroLocusHomeomorph`。 | 照合済み |
| I.1.2.6 | 84 | 局所化した環のスペクトルは、分母集合と交わらない素イデアルの部分空間。`localizationHomeomorph`。 | 照合済み |
| I.1.2.7 | 84 | 稠密像と核の冪零性の同値。`PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical`。 | 照合済み。原文の射 `A' → A` に従い、核と冪零根基は始域 `A'` のイデアルとして比較。 |

## I.1.3 加群に付随する層

[Lean モジュール](../../ProjectSinthome/EGAI/AssociatedSheaf.lean)の宣言は `ProjectSinthome.EGAI.AssociatedSheaf` にあります。

| 原典 | 頁 | 主張と対応する宣言 | 状況 |
| --- | --- | --- | --- |
| I.1.3.1 | 84 | 分母集合の飽和により局所化の普遍性は変わらない。環には `IsLocalization.saturation_iff`、加群には `isLocalizedModule_saturation`。 | 照合済み |
| I.1.3.2 | 84 | 基本開集合の包含に関する六つの同値条件。`basicOpen_le_tfae`。 | 照合済み。条件 (a)(b) の飽和と包含の向きを画像で確認。 |
| I.1.3.3 | 84–85 | 基本開集合の包含に沿う局所化写像、合成、点での帰納極限。`basicOpenLocalizationMap` と `basicOpenLocalizationMap_comp`。 | 照合済み。加群の帰納極限は `basicNeighborhoodCoconeIsColimit`、環の帰納極限は `basicNeighborhoodRingCoconeIsColimit`。いずれも基本開近傍から点での局所化に至る標準写像を使う。 |
| I.1.3.4 | 85 | 構造層と付随層は `Spec.structureSheaf` と `tilde`。基本開集合上での局所化と制限の整合は `basicOpenSectionsIso_restrict`。茎の局所化は `StructureSheaf.stalkIso` と `moduleStalkIso`。 | 照合済み。`basicOpenSectionsIso_germ` が式 (1.3.4.1) の芽と局所化写像の一致を示し、`basicOpenSectionsIso_evaluate` が評価との一致を示す。 |
| I.1.3.5 | 85 | `tilde.functor` の完全性は `tilde_preservesHomology`。切断上で写像が局所化した加群写像に一致することから単射の保存を示し、左随伴性による余核の保存と組み合わせる。 | 照合済み。基本開集合と茎での写像は `basicOpenSectionsIso_natural` と `moduleStalkIso_natural`、台の一致は `tilde_stalk_nontrivial_iff_mem_support`。 |
| I.1.3.6 | 86 | `D(f)` と `Spec(A_f)` の同定は `AlgebraicGeometry.basicOpenIsoSpecAway`。 | 照合済み。`restrictTildeAwayIso` が局所化した加群の付随層を `M̃` の制限と比較する。射に対する自然性は `restrictTildeAwayIso_naturality`。 |
| I.1.3.7 | 86–87 | `M_f ≃ Γ(D(f), M̃)` は `basicOpenSectionsIso`、分数の像は `basicOpenSectionsIso_mk`。構造層の環同型は `structureSheafBasicOpenIso`、大域切断は `AlgebraicGeometry.tilde.isoTop`。 | 照合済み。`basicOpenSectionsLinearIso` は構造層の切断環上の線形同型。 |
| I.1.3.8 | 87 | 付随層関手の充満忠実性は `AlgebraicGeometry.tilde.fullyFaithfulFunctor`。零対象との同値は `isZero_tilde_iff`。 | 照合済み |
| I.1.3.9 | 87–88 | `tildeKernelIso`、`tildeImageIso`、`tildeCokernelIso` は標準的な随伴・完全関手の比較。`tilde.adjunction` は帰納極限と直和を含む余極限の保存を与える。 | 照合済み。`mono_tilde_map_iff`、`epi_tilde_map_iff`、`isIso_tilde_map_iff` が単射・全射・同型を特徴づける。有限生成の対応は `moduleFinite_iff_tilde_finite_generatingSections`。 |
| I.1.3.10 | 88 | `ModuleCat.subobjectModule` で部分加群を部分対象として扱える。和と共通部分の保存は `tildeSubobject_sup` と `tildeSubobject_inf`、包含の反映は `tildeSubobject_le_iff`。 | 照合済み |
| I.1.3.11 | 88 | 付随層の本質像での大域切断の完全性は `globalSections_exact_iff_of_essImage`。 | 照合済み |
| I.1.3.12 | 88–89 | 加群側のテンソル積は `localizedTensorComparisonOverLocalization` とその純テンソル上の式。有限表示の加群の Hom は `localizedHomComparison`。 | 照合済み。(i) の層化は `tildeSheafTensorIso`、純テンソル上の標準写像は `rawOpenTensorModuleCatApp_tmul`。(ii) は有限表示のもとで `basicOpenTildeHomSectionsEquiv` により基本開集合の切断と実際の制限層間の射を比較する。`basicOpenTildeHomSectionsEquiv_naturality` が制限との整合を示し、`internalHomSheafIso` で開基から層全体に延長する。 |
| I.1.3.13 | 89–90 | 可換代数の付随環層とその切断は `affineAlgebraSheaf` と `affineAlgebraBasicOpenIso`。加群の付随層は `affineAlgebraModuleFunctor`、構造層上での標準比較は `affineAlgebraModuleRestrictScalarsIso`。 | 照合済み。代数の作用を保った付随層関手は `affineAlgebraModuleFunctor_preservesHomology` により完全。有限型性は `affineAlgebraModuleFunctor_isFiniteType_iff`、テンソル積は `affineAlgebraSheafTensorIso`、イデアルの作用の像は `affineAlgebraSheafIdealActionImageIso`。次数付き加群の直和は `tildeSummandCofanIsColimit`、基本開集合上の積と作用の次数は `localizedGradedAlgebra` と `localized_graded_smul`。内部 Hom の基本開集合上の比較は `affineAlgebraBasicHomSectionsEquiv`、逆像の基本開集合と制限写像を通した比較は `affineAlgebraInternalHomBasisIso`、局所化の可換図式は `affineAlgebraAwayTransition_square`、層としての比較は `affineAlgebraInternalHomIso`。 |
| I.1.3.14 | 90 | 付随層が部分加群で生成される部分代数を保存する。 | 照合済み。`affineAdjoinSheafMap_mono` は付随代数層が部分層として入ることを示し、`affineAdjoinSheafMap_basicOpen_range_span` は基本開集合での像を元の部分加群の局所化が生成する代数と同定する。 |

## 検証

2026-12-15 に `lake build --wfail` の 3,252 ジョブが成功しました。推移的な公理監査では、§1 の実装モジュールに含まれる 1,183 宣言と、台帳で参照する mathlib の 88 宣言を検査しました。依存する公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内でした。

初稿との主な差分は、I.1.1.15 の Jacobson 根基、I.1.2.2.2 の基本開集合と I.1.2.2.3 の閉包、I.1.3.2 の飽和の包含方向を原典画像で確定したことです。I.1.3.7 では mathlib の付随層 `tilde` に切り替え、局所化の普遍性から標準同型を作り、分数の像と制限写像への両立を検査しました。

追加の I.1.3.5、I.1.3.8–11 の宣言は[完全性と大域切断](../../ProjectSinthome/EGAI/AssociatedSheaf/Exact.lean)と[部分対象](../../ProjectSinthome/EGAI/AssociatedSheaf/Subobjects.lean)にあります。上の公理監査には I.1.4–1.7 の実装も含まれます。I.1.4–1.7 は[続きの原典台帳](EGAI-1.4-1.7.md)を参照してください。
