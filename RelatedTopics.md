# Related topics

This page lists topics of complex geometry that this library does not plan to cover at present, or may cover only in part, and where a Lean 4 formalization can be found. It was last updated on 2027-01-01.

For every linked declaration we read the statement and its docstring in the source at the given revision. We did not build these libraries, trace the proofs or audit their axioms, and we did not compare their definitions with the ones used here. "Not found" means that our searches of the libraries named on this page and of public repositories found nothing. The searches were made by topic and by file name, and they can miss a result with an unexpected name. Corrections and pointers are welcome in an issue.

## Complex analytic geometry, formalized elsewhere

| Topic | Where | Setting |
|---|---|---|
| Stein spaces: Cartan's theorems A and B | ANNS, [`IsStein.theoremA`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/Oka/SteinA.lean#L99) and [`IsStein.theoremB`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/Oka/SteinB.lean#L95). A part of these sources is [included here](vendor/README.md) for the coherence and finiteness theorems | Locally ringed spaces and the atlases of ANNS |
| Levi problem | ANNS, [`domain_iff_levi`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/CartanLevi.lean#L29) and the theorems after it | Open subsets of $\mathbb C^n$ with regular boundary |
| Function theory of several complex variables on domains: Hartogs phenomena, Weierstrass preparation, holomorphic convexity, plurisubharmonic functions | [lean-SCV](https://github.com/bjbraams/lean-SCV/blob/8e67c93adb9342d922c06bf1fbe5301a98847c0e/SCVMainTheorems.md) (description of the coverage read, not the statements) | Open subsets of complex normed spaces. No manifolds or sheaves |
| Ohsawa–Takegoshi $L^2$ extension theorem | [l2-extension-lean](https://github.com/callitanything/l2-extension-lean/tree/47deb42832d3d83cd31797814ad262438bfa878f), [`IsBoundedCompleteKahlerDomain.hasExtensionEstimate`](https://github.com/callitanything/l2-extension-lean/blob/47deb42832d3d83cd31797814ad262438bfa878f/KahlerExtension/MainTheorems.lean#L107). The same package has a converse for bounded domains (description of the coverage read, not the statements) | Bounded domains with a complete Kähler form in a finite-dimensional complex inner product space, not necessarily pseudoconvex. Extension from complex affine subspaces of any codimension $k$ for plurisubharmonic weights, with the constant $(\max(1,\mathrm{diam}\,D)^2\cdot16\pi)^k$. No manifolds or bundles, and not the optimal constant |
| Chow's theorem: analytic subsets of projective space are algebraic | ANNS, [`Chow.chow`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/ChowProjective.lean#L47) | Projective space with the atlas of ANNS |
| Serre's GAGA for proper schemes over $\mathbb C$ | [`gagaFull_proper`](https://github.com/chrisflav/oka/blob/60e2b6115f79362c3e0f96899499808f451c494d/Oka/Analytification/GAGA/Proper/Equivalence.lean#L101) | Schemes and their analytifications |
| Riemann existence theorem: finite étale covers of a scheme and of its analytification | [`riemannExistenceTheorem`](https://github.com/chrisflav/oka/blob/60e2b6115f79362c3e0f96899499808f451c494d/Oka/Analytification/RET/RiemannExistence.lean#L27) | Schemes locally of finite type over $\mathbb C$ |
| Leray spectral sequence | TauCeti, [`Leray/SpectralSequence.lean`](https://github.com/TauCetiProject/TauCeti/blob/38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99/TauCeti/CategoryTheory/Sites/SheafCohomology/Leray/SpectralSequence.lean) | Sheaves of abelian groups on sites |
| Lefschetz hyperplane theorem in homotopy and homology | TauCeti, [`Lefschetz.lean`](https://github.com/TauCetiProject/TauCeti/blob/38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99/TauCeti/Geometry/Manifold/Projectivization/Lefschetz.lean) | Closed subsets of complex projective space, by Morse theory |
| $\mathrm{Pic}^0$ of a compact Kähler manifold is a complex torus | ANNS, [`proposition_2_138`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/PicardTorusTheorem.lean#L56) | Atlases of ANNS |
| Uniformization of simply connected Riemann surfaces | ANNS, [`theorem_2_176`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/UniformKoebe.lean#L55) | Second countable Riemann surfaces with the atlas of ANNS |
| Riemann mapping theorem | TauCeti, [`riemannMapping`](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/Analysis/Complex/Conformal/RiemannMapping/Existence.lean#L88) | Simply connected proper open subsets of $\mathbb C$. Existence only |
| Riemann–Hurwitz formula for canonical divisors | TauCeti, [`RiemannHurwitz.lean`](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/Analysis/Complex/RiemannSurface/Differential/RiemannHurwitz.lean#L11) | Finite holomorphic maps of compact Riemann surfaces. The module description says that the comparison with $2g-2$ is not made in that file |
| Appell–Humbert theorem for factors of automorphy | TauCeti, [`existsUnique_isHermitian_and_eq_changeFrame`](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/Analysis/Complex/AppellHumbert/Classification.lean#L255) | A full lattice in a finite-dimensional complex vector space |
| Calabi conjecture and Ricci-flat Kähler metrics | [`calabiConjecture` and `ricciFlat_of_firstChernClass_eq_zero`](https://github.com/wxkj99/calabi-yau/blob/91b1ddf000c7028bc42ae6102eba0e2042eb37ff/Comparator/Challenge.lean#L81) | Compact connected Kähler manifolds in the manifolds of Mathlib |
| Lelong numbers and Siu's decomposition of positive closed currents | ANNS, [`theorem_2_103_direct`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) | Complex manifolds as locally ringed spaces |
| $L^2$ estimates for $\bar\partial$ with singular metrics | ANNS, [`estimate_187`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/MetricExhaustionTheorems.lean#L55) | Kähler manifolds with a plurisubharmonic exhaustion |
| Resolution of singularities of reduced complex spaces | [`exists_surjective_resolution_of_isReduced`](https://github.com/resolutionorg/hironaka/blob/044d89c9455859446fc5e986667319f910e15f4b/Hironaka/Resolution/Analytic/Kol07Thm45/ResolutionAssembly.lean#L275) and ANNS, [`theorem_2_72_ordered`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean#L58) | Complex analytic spaces, in two different models |
| Grauert's contraction and the criterion for exceptional sets | ANNS, [`contraction`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/GrauertContraction.lean#L49) and [`exceptional_iff`](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterIII/GrauertContraction.lean#L74) | Complex spaces as locally ringed spaces |

Kodaira vanishing is [proved here](MainTheorems.md#kodaira-and-nakano-vanishing), and the embedding theorem is planned. The row on $\mathrm{Pic}^0$ of a compact Kähler manifold is a consequence of Hodge theory and may be added here later. See the [open issues](https://github.com/callitanything/lean-complex-geometry/issues?q=is%3Aissue%20is%3Aopen%20label%3Aroadmap).

## Algebraic counterparts, formalized elsewhere

These results concern schemes. This library works with complex manifolds and does not compare the two settings, except through the rows on GAGA and on the Riemann existence theorem above.

| Topic | Where | Setting |
|---|---|---|
| Duality with a dualizing complex | Stacks, [`extDualityAddEquiv`](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Duality/ProperOverFieldDuality.lean#L583) | Quasi-compact quasi-separated schemes over a field |
| Hodge-to-de Rham spectral sequence | Stacks, [`exists_hodgeToDeRhamSpectralSequence`](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/DeRham/HodgeFiltration/HodgeToDeRhamSpectralSequence.lean#L273) | Ringed spaces with a de Rham complex. Existence and convergence, not degeneration |
| Intersection product on Chow groups | Stacks, [`intersectionProduct`](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Chow/IntersectionProduct.lean#L254) | Schemes over a field. See the source for the hypotheses |
| Castelnuovo's contraction of an exceptional curve of the first kind | TauCeti, [`exists_contraction_of_isAmple`](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/AlgebraicGeometry/IntersectionNumber/ExceptionalCurve/Castelnuovo.lean#L171) | Schemes proper over a Noetherian ring with an ample line bundle |
| Kodaira–Spencer class of a morphism | TauCeti, [`kodairaSpencerClass`](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/AlgebraicGeometry/Modules/Differentials/KodairaSpencer.lean#L66) | Morphisms of schemes with injective cotangent map |
| The K3 lattice $U^3\oplus E_8(-1)^2$ | TauCeti, [`k3Lattice`](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/LinearAlgebra/IntegralLattice/K3Lattice/Basic.lean#L102) | Integral lattices. No comparison with the cohomology of a K3 surface |

## Not planned at present and not found elsewhere

| Topic | Remark |
|---|---|
| Deformations of compact complex manifolds: Kodaira–Spencer map of a family, Kuranishi family | The algebraic Kodaira–Spencer class is in the table above |
| Frölicher spectral sequence of a complex manifold | The algebraic Hodge-to-de Rham sequence is in the table above |
| Bott–Chern and Aeppli cohomology | |
| Serre duality on singular or nonreduced complex spaces, including effective Cartier divisors | Duality for schemes over a field is in the table above |
| Albanese map of a compact complex manifold | |
| A compact complex surface with even first Betti number is Kähler | The converse, for compact Kähler manifolds of every dimension, is [proved in this library](MainTheorems.md#hodge-decomposition) |
| Moishezon manifolds and algebraic reduction | The algebraic dimension of compact complex surfaces is used in this library |
| Newlander–Nirenberg theorem for smooth or less regular almost complex structures | |
| Period map and Torelli theorem for K3 surfaces | The K3 lattice is in the table above |
| Hermite–Einstein metrics on stable bundles (Kobayashi–Hitchin correspondence) | |
| Kähler–Einstein metrics with nonzero Einstein constant | The Ricci-flat case is in the first table |

The dates of the searches are 2026-12-31 and 2027-01-01.
