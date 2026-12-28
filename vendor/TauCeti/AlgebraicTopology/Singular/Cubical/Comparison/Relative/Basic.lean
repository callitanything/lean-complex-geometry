/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Relative/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The relative comparison of cubical and simplicial singular chains

For a topological pair `P = (X, A)`, the **relative normalized cubical chain complex**
`P.cubicalChainComplex k` is the cokernel of the map of normalized cubical chains induced by the
inclusion `A → X`.  This inclusion is injective on normalized chains
(`NormalizedCubicalChain.map_injective`), so the sequence `0 ⟶ N(A) ⟶ N(X) ⟶ N(X, A) ⟶ 0` is
short exact (`TopPair.shortExact_cubicalChainComplexShortComplex`). In each degree it splits, since
the push-forward along the inclusion `A → X` has a left inverse
(`NormalizedCubicalChain.exists_comp_map_eq_id`), so the relative chains are projective modules.

The comparison maps of `TauCeti.cubicalSingularHomotopyEquiv` are natural, so they carry the
chains of `A` into those of `A` and induce maps of relative chain complexes in both directions
(`TopPair.singularToCubicalRel`, `TopPair.cubicalToSingularRel`).  By the five lemma, applied to
the long exact homology sequences, both are quasi-isomorphisms, so relative cubical homology is
relative singular homology (`TopPair.singularCubicalHomologyIso`), naturally in the pair.  Its
inverse is induced by `TopPair.cubicalToSingularRel`, because the natural homotopy between the
composite on simplicial chains and the identity descends to relative chains
(`TopPair.singularToCubicalRelCompHomotopy`).  The
relative homotopy invariance of cubical homology is transported from the simplicial one
(`TopPair.Homotopy.congr_homologyMap_cubicalChainComplexMap`).

## Main definitions

* `TopPair.cubicalChainComplex k P`: the relative normalized cubical chain complex of a pair.
* `TopPair.cubicalChainComplexMap k f`: the chain map induced by a map of pairs.
* `TopPair.IsCubicalRepresentative k c μ`: a normalized cubical chain of the ambient space is a
  relative cycle with relative class `μ`; every class has one
  (`TopPair.exists_isCubicalRepresentative`).
* `TopPair.cubicalChainComplexXDesc k g hg`: a linear map out of the chains of the ambient space,
  vanishing on the chains of the subspace, descended to the relative chains.
* `TopPair.cubicalChainOfCube k c`, `TopPair.cubicalCycleOfCube k c hc`: a singular cube as a
  relative chain, and as a relative cycle when it sends the boundary of the cube into the subspace.
  Linear maps out of the relative chains are determined by their values on these
  (`TopPair.cubicalChainComplexX_linearMap_ext`).
* `TopPair.cubicalChainComplexMap_f_cubicalChainOfCube`, `TopPair.cyclesMap_cubicalCycleOfCube`:
  their naturality in maps of pairs, and `TopPair.d_cubicalChainOfCube_eq_sum`: the relative
  boundary of a cube is the signed sum of its faces.
* `TopPair.cubicalBoundaryChainOfCube k c hc`, `TopPair.cubicalBoundaryCycleOfCube k c hc`: the
  boundary of a cube sending the boundary of the cube into the subspace, as a chain and as a cycle
  of the subspace (`TopPair.map_cubicalBoundaryChainOfCube`).
* `TopPair.singularToCubicalRel k P`, `TopPair.cubicalToSingularRel k P`: the relative comparison
  maps. Under the identification `TopPair.cokernelSingularChainComplexIso` of relative singular
  chains with a cokernel, the latter is the map of cokernels induced by `TauCeti.cubicalToSingular`
  (`TopPair.cokernel_map_cubicalToSingular_comp`).
* `TopPair.singularCubicalHomologyIso k P n`: relative cubical homology is relative singular
  homology.
* `TopPair.singularToCubicalRelCompHomotopy k P`: the relative comparison maps compose to a map
  homotopic to the identity on relative simplicial chains.

## Main results

* The terms of `TopPair.cubicalChainComplex k P` are projective `k`-modules (an instance), and in
  each degree the chains of the subspace split off those of the ambient space
  (`TopPair.isSplitMono_normalizedCubicalChainComplex_map_f`).
* `TopPair.cokernel_π_f_map_eq_zero_of_range_subset`: a chain pushed forward along a map with
  values in the subspace vanishes in the relative chains.
* `TopPair.quasiIso_singularToCubicalRel`, `TopPair.quasiIso_cubicalToSingularRel`: the relative
  comparison maps are quasi-isomorphisms.
* `TopPair.cubicalChainComplexMap_eq_zero_of_fac`: a map of pairs whose ambient map factors
  through the target subspace induces the zero map on relative cubical chains.
* `TopPair.homologyMap_cubicalChainComplexMap_eq`: on relative cubical homology, a map of pairs
  induces its relative singular homology map, conjugated by the comparison isomorphisms.
* `TopPair.singularHomologyπ_singularCubicalHomologyIso_inv_eq_zero_iff`: the singular class of a
  cubical cycle of `X` vanishes in `Hₙ(X, S)` exactly when the cycle is a boundary modulo the
  chains supported in `S`.
* `TopPair.Homotopy.congr_homologyMap_cubicalChainComplexMap`: homotopic maps of pairs induce the
  same map on relative cubical homology.
* `TopPair.IsCubicalRepresentative.map`: a map of pairs carries a representative of a relative
  class to a representative of its image.
* `TopPair.exists_isCubicalRepresentative_of_d_mem`, `TopPair.IsCubicalRepresentative.eq_zero_iff`:
  relative cycles represent relative classes, and represent the zero class exactly when they are
  relative boundaries.
* `TopPair.exists_isCubicalRepresentative_of_dim_zero`: every chain of dimension `0` represents a
  relative class.
* `TopPair.exists_isCubicalRepresentative_ofCube`: a cube sending the boundary of the cube into the
  subspace represents a relative class.
* `TopPair.isCubicalRepresentative_d`: a boundary represents the zero class.
* `TopPair.IsCubicalRepresentative.sum`, `TopPair.IsCubicalRepresentative.neg`,
  `TopPair.IsCubicalRepresentative.smul`, `TopPair.IsCubicalRepresentative.zsmul`,
  `TopPair.IsCubicalRepresentative.unique`:
  representatives are linear and determine their class.
* `TopPair.IsCubicalRepresentative.of_sub_mem_range`: a representative may be changed by a chain
  of the subspace.
* `TopPair.mem_range_map_ofInclusion_iff`, `TopPair.sub_mem_range_map_ofInclusion`: for nested
  subsets `A ⊆ T` of a space, the chains of the subspace of the pair `(T, A)` are the chains of `T`
  whose push-forward is supported in `A`.
* `TopPair.sub_d_mem_range_ofSubset_map_f_iff`, `TopPair.d_mem_range_ofSubset_map_f_iff`: for the
  pair `(X, S)` of a subset, relative boundaries and relative cycles on chains of `X`, read as
  support conditions in `S`.
* `TopPair.quasiIsoAt_cubicalChainComplexMap_iff`: a map of pairs induces a quasi-isomorphism of
  relative chains in a degree exactly when, on chains of the ambient spaces, every relative cycle
  of the target is the image of a relative cycle up to a boundary and the chains of the subspace,
  and every relative cycle whose image bounds modulo the subspace bounds modulo the subspace.
* `TopPair.exists_boundary_eq_sub_add_map_of_injective`: when `Hₙ(X) → Hₙ(X, A)` is injective
  and `s`, `s'` are relative cycles representing the same class, any cycle `s - s' + a` with `a` a
  chain of `A` is a boundary.

* `TopPair.boundary_ofCube_comp`: compute the boundary of a cube mapped out of a pair, from
  the map on its subspace.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter VII.
* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton, 1952,
  Chapters I–III.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe u


namespace TopPair

variable (k : Type u) [Ring k]

/-- The inclusion of a subspace induces a monomorphism of normalized cubical chains. -/
instance mono_normalizedCubicalChainComplex_map (P : TopPair.{u}) :
    Mono ((normalizedCubicalChainComplex k).map P.map) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2
    (NormalizedCubicalChain.map_injective k P.map.hom P.isEmbedding_map.injective n)

/-- The **relative normalized cubical chain complex** of a topological pair `(X, A)`: the
cokernel of the map of normalized cubical chains induced by the inclusion `A → X`. -/
abbrev cubicalChainComplex (P : TopPair.{u}) : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel ((normalizedCubicalChainComplex k).map P.map)

/-- The chains of the subspace vanish degreewise in the relative normalized cubical chains of a
pair. -/
@[reassoc (attr := simp)]
theorem cubicalChainComplex_condition_f (P : TopPair.{u}) (n : ℕ) :
    ((normalizedCubicalChainComplex k).map P.map).f n ≫
      (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f n = 0 := by
  simp [← HomologicalComplex.comp_f]

/-- The sequence `N(A) ⟶ N(X) ⟶ N(X, A)` of normalized cubical chain complexes of a pair. -/
abbrev cubicalChainComplexShortComplex (P : TopPair.{u}) :
    ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition ((normalizedCubicalChainComplex k).map P.map))

/-- The normalized cubical chain sequence of a pair is short exact. -/
theorem shortExact_cubicalChainComplexShortComplex (P : TopPair.{u}) :
    (P.cubicalChainComplexShortComplex k).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (mono_normalizedCubicalChainComplex_map k P) (by dsimp; infer_instance)

/-- A normalized cubical `n`-chain `c` of the ambient space of a pair `(X, A)` **represents** the
class `μ` of the relative cubical homology `Hₙ(X, A)` when its image in the relative chains is a
relative cycle whose class is `μ`. -/
def IsCubicalRepresentative (P : TopPair.{u}) {n : ℕ} (c : NormalizedCubicalChain P.fst k n)
    (μ : (P.cubicalChainComplex k).homology n) : Prop :=
  ∃ r : (P.cubicalChainComplex k).cycles n,
    ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f n).hom c =
        ((P.cubicalChainComplex k).iCycles n).hom r ∧
      ((P.cubicalChainComplex k).homologyπ n).hom r = μ

variable {k} in
theorem isCubicalRepresentative_iff {P : TopPair.{u}} {n : ℕ}
    (c : NormalizedCubicalChain P.fst k n) (μ : (P.cubicalChainComplex k).homology n) :
    P.IsCubicalRepresentative k c μ ↔ ∃ r : (P.cubicalChainComplex k).cycles n,
      ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f n).hom c =
          ((P.cubicalChainComplex k).iCycles n).hom r ∧
        ((P.cubicalChainComplex k).homologyπ n).hom r = μ :=
  Iff.rfl

/-- The map of relative normalized cubical chains induced by a map of pairs. -/
def cubicalChainComplexMap {P P' : TopPair.{u}} (f : P ⟶ P') :
    P.cubicalChainComplex k ⟶ P'.cubicalChainComplex k :=
  cokernel.map _ _ ((normalizedCubicalChainComplex k).map (Hom.snd f))
    ((normalizedCubicalChainComplex k).map (Hom.fst f)) (by
      rw [← Functor.map_comp, ← Functor.map_comp, Hom.w])

@[reassoc (attr := simp)]
theorem π_cubicalChainComplexMap {P P' : TopPair.{u}} (f : P ⟶ P') :
    cokernel.π _ ≫ cubicalChainComplexMap k f =
      (normalizedCubicalChainComplex k).map (Hom.fst f) ≫ cokernel.π _ := by
  simp [cubicalChainComplexMap]

/-- Element-wise form of `TopPair.π_cubicalChainComplexMap`: a map of pairs sends the class of a
chain of the ambient space to the class of its push-forward along the map of ambient spaces. -/
@[simp]
theorem π_cubicalChainComplexMap_f_apply {P P' : TopPair.{u}} (f : P ⟶ P') (n : ℕ)
    (x : ((normalizedCubicalChainComplex k).obj P.fst).X n) :
    (cubicalChainComplexMap k f).f n
        ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f n x) =
      (cokernel.π ((normalizedCubicalChainComplex k).map P'.map)).f n
        (NormalizedCubicalChain.map k (Hom.fst f).hom n x) :=
  ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.f n) (π_cubicalChainComplexMap k f)) x

variable {k} in
/-- A map of pairs sends a representative of a relative class to a representative of its image:
the push-forward of the chain along the map of ambient spaces. -/
theorem IsCubicalRepresentative.map {P P' : TopPair.{u}} (f : P ⟶ P') {n : ℕ}
    {c : NormalizedCubicalChain P.fst k n} {μ : (P.cubicalChainComplex k).homology n}
    (h : P.IsCubicalRepresentative k c μ) :
    P'.IsCubicalRepresentative k (NormalizedCubicalChain.map k (Hom.fst f).hom n c)
      (HomologicalComplex.homologyMap (cubicalChainComplexMap k f) n μ) := by
  obtain ⟨r, hc, rfl⟩ := h
  refine ⟨(HomologicalComplex.cyclesMap (cubicalChainComplexMap k f) n).hom r, ?_, ?_⟩
  · refine (π_cubicalChainComplexMap_f_apply k f n c).symm.trans ?_
    rw [hc, ← ModuleCat.comp_apply, ← HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  · rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]

@[simp]
theorem cubicalChainComplexMap_id (P : TopPair.{u}) :
    cubicalChainComplexMap k (𝟙 P) = 𝟙 (P.cubicalChainComplex k) :=
  coequalizer.hom_ext (by simp)

@[simp]
theorem cubicalChainComplexMap_comp {P P' P'' : TopPair.{u}} (f : P ⟶ P') (g : P' ⟶ P'') :
    cubicalChainComplexMap k (f ≫ g) = cubicalChainComplexMap k f ≫ cubicalChainComplexMap k g :=
  coequalizer.hom_ext (by simp)

/-! ### Quasi-isomorphisms on chains of the ambient spaces -/

/-! ### Representatives of relative classes -/

section Representative

variable {k} {P : TopPair.{u}} {n : ℕ}

/-- A chain represents at most one relative class. -/
theorem IsCubicalRepresentative.unique {c : ((normalizedCubicalChainComplex k).obj P.fst).X n}
    {μ μ' : (P.cubicalChainComplex k).homology n} (h : P.IsCubicalRepresentative k c μ)
    (h' : P.IsCubicalRepresentative k c μ') : μ = μ' := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨r', hr', rfl⟩ := h'
  rw [(P.cubicalChainComplex k).moduleCat_iCycles_injective n (hr.symm.trans hr')]

end Representative

section Support

variable {k} {X : Type u} [TopologicalSpace X]

end Support

/-- A map of pairs `f : (X, A) ⟶ (X', A')` whose map of ambient spaces factors through the
subspace `A'` induces the zero map on relative cubical chains. -/
theorem cubicalChainComplexMap_eq_zero_of_fac {P P' : TopPair.{u}} (f : P ⟶ P')
    (g : P.fst ⟶ P'.snd) (hg : g ≫ P'.map = Hom.fst f) : cubicalChainComplexMap k f = 0 := by
  rw [← cancel_epi (cokernel.π _), π_cubicalChainComplexMap, comp_zero, ← hg, Functor.map_comp,
    Category.assoc, cokernel.condition, comp_zero]

/-! ### Singular cubes as relative chains -/

/-- A singular cube of the ambient space of `P`, as a relative normalized cubical chain of `P`. -/
def cubicalChainOfCube {P : TopPair.{u}} {m : ℕ} (c : SingularCube P.fst m) :
    (P.cubicalChainComplex k).X m :=
  (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f m
    ((normalizedCubicalChainComplexXEquiv P.fst m).symm (NormalizedCubicalChain.ofCube P.fst k c))

theorem cubicalChainOfCube_def {P : TopPair.{u}} {m : ℕ} (c : SingularCube P.fst m) :
    cubicalChainOfCube k c =
      (cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f m
        ((normalizedCubicalChainComplexXEquiv P.fst m).symm
          (NormalizedCubicalChain.ofCube P.fst k c)) :=
  (rfl)

/-- The projection to the relative chains sends a cube of the ambient space to its relative
chain. -/
theorem cokernel_π_f_ofCube {P : TopPair.{u}} {m : ℕ} (c : SingularCube P.fst m) :
    ((cokernel.π ((normalizedCubicalChainComplex k).map P.map)).f m).hom
        (NormalizedCubicalChain.ofCube P.fst k c) =
      cubicalChainOfCube k c := by
  rw [cubicalChainOfCube_def, normalizedCubicalChainComplexXEquiv_symm_apply]

/-- A singular cube sending the boundary of the cube into the subspace is a relative cycle. -/
theorem d_cubicalChainOfCube {P : TopPair.{u}} {m : ℕ} {c : SingularCube P.fst (m + 1)}
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    (P.cubicalChainComplex k).d (m + 1) m (cubicalChainOfCube k c) = 0 := by
  -- The boundary of `c` is a chain of the subspace, which vanishes in the relative chains.
  obtain ⟨a, ha⟩ :
      NormalizedCubicalChain.boundary P.fst k m (NormalizedCubicalChain.ofCube P.fst k c) ∈
        LinearMap.range (NormalizedCubicalChain.map k P.map.hom m) := by
    rw [NormalizedCubicalChain.boundary_ofCube]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_) <;>
      refine NormalizedCubicalChain.ofCube_mem_range_map k P.isEmbedding_map.isInducing ?_ <;>
      rintro _ ⟨y, rfl⟩ <;>
      rw [SingularCube.face_apply] <;>
      exact hc ⟨i, by simp⟩
  have hd : ((normalizedCubicalChainComplex k).obj P.fst).d (m + 1) m
      ((normalizedCubicalChainComplexXEquiv P.fst (m + 1)).symm
        (NormalizedCubicalChain.ofCube P.fst k c)) =
        ((normalizedCubicalChainComplex k).map P.map).f m
          ((normalizedCubicalChainComplexXEquiv P.snd m).symm a) :=
    (normalizedCubicalChainComplex_obj_d_apply P.fst m _).trans
      (ha.symm.trans (normalizedCubicalChainComplex_map_f_apply P.map m a).symm)
  rw [cubicalChainOfCube, HomologicalComplex.Hom.comm_apply, hd]
  exact congr(ModuleCat.Hom.hom $(cubicalChainComplex_condition_f k P m) _)

/-- A singular cube sending the boundary of the cube into the subspace, as a relative cycle of the
normalized cubical chains of `P`. -/
def cubicalCycleOfCube {P : TopPair.{u}} {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    (P.cubicalChainComplex k).cycles (m + 1) :=
  HomologicalComplex.moduleCatCyclesMk _ (cubicalChainOfCube k c) m (by simp)
    (d_cubicalChainOfCube k hc)

@[simp]
theorem iCycles_cubicalCycleOfCube {P : TopPair.{u}} {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    (P.cubicalChainComplex k).iCycles (m + 1) (cubicalCycleOfCube k c hc) =
      cubicalChainOfCube k c :=
  HomologicalComplex.iCycles_moduleCatCyclesMk ..

/-! ### The boundary of a relative cube -/

section BoundaryOfCube

variable {P : TopPair.{u}}

/-- The faces of a cube sending the boundary of the cube into the subspace take values in the
subspace. -/
theorem face_mem_range_map {m : ℕ} {c : SingularCube P.fst (m + 1)}
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) (i : Fin (m + 1))
    {t : unitInterval} (ht : t = 0 ∨ t = 1) (x : Fin m → unitInterval) :
    SingularCube.face i t c x ∈ Set.range P.map := by
  rw [SingularCube.face_apply]
  exact hc ⟨i, by simpa using ht⟩

/-- The **boundary of a relative cube**, read in the subspace. A singular cube `c` of `X` sending
the boundary of the cube into `A` has its faces in `A`, and this is the signed sum
`∑ᵢ (-1)ⁱ (cᵢ⁰ - cᵢ¹)` of these faces as a normalized cubical chain of `A`. Its image in `X` is
the boundary of `c` (`TopPair.map_cubicalBoundaryChainOfCube`). -/
def cubicalBoundaryChainOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    NormalizedCubicalChain P.snd k m :=
  ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
    (NormalizedCubicalChain.ofCube P.snd k
        (P.liftSnd (SingularCube.face i 0 c) (face_mem_range_map hc i (.inl rfl))) -
      NormalizedCubicalChain.ofCube P.snd k
        (P.liftSnd (SingularCube.face i 1 c) (face_mem_range_map hc i (.inr rfl))))

/-- The boundary of a relative cube is the signed sum `∑ᵢ (-1)ⁱ (cᵢ⁰ - cᵢ¹)` of its faces, lifted
to the subspace. -/
theorem cubicalBoundaryChainOfCube_def {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    cubicalBoundaryChainOfCube k c hc =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
        (NormalizedCubicalChain.ofCube P.snd k (P.liftSnd (SingularCube.face i 0 c) fun x ↦ by
            rw [SingularCube.face_apply]; exact hc ⟨i, by simp⟩) -
          NormalizedCubicalChain.ofCube P.snd k (P.liftSnd (SingularCube.face i 1 c) fun x ↦ by
            rw [SingularCube.face_apply]; exact hc ⟨i, by simp⟩)) :=
  (rfl)

/-- The boundary of a relative cube, read in the subspace, is carried to the boundary of the cube
by the inclusion of the subspace. -/
@[simp]
theorem map_cubicalBoundaryChainOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    NormalizedCubicalChain.map k P.map.hom m (cubicalBoundaryChainOfCube k c hc) =
      NormalizedCubicalChain.boundary P.fst k m (NormalizedCubicalChain.ofCube P.fst k c) := by
  have h (g : SingularCube P.fst m) (hg : ∀ x, g x ∈ Set.range P.map) :
      P.map.hom.comp (P.liftSnd g hg) = g := ContinuousMap.ext (map_liftSnd g hg)
  simp [cubicalBoundaryChainOfCube, NormalizedCubicalChain.boundary_ofCube,
    NormalizedCubicalChain.map_ofCube, h]

/-- The boundary of a mapped cube is the pushforward of its lifted boundary in the subspace
of a pair. -/
theorem boundary_ofCube_comp {Y : Type*} [TopologicalSpace Y] (P : TopPair.{u})
    {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map))
    (q : C(P.fst, Y)) :
    NormalizedCubicalChain.boundary Y k m
      (NormalizedCubicalChain.ofCube Y k (q.comp c)) =
      NormalizedCubicalChain.map k (q.comp P.map.hom) m
        (P.cubicalBoundaryChainOfCube k c hc) := by
  rw [NormalizedCubicalChain.map_comp, LinearMap.comp_apply, map_cubicalBoundaryChainOfCube,
    NormalizedCubicalChain.map_boundary_apply, NormalizedCubicalChain.map_ofCube]

/-- The boundary of a relative cube, read in the subspace, is a cycle. -/
@[simp]
theorem boundary_cubicalBoundaryChainOfCube {m : ℕ} (c : SingularCube P.fst (m + 2))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 2))) (Set.range P.map)) :
    NormalizedCubicalChain.boundary P.snd k m (cubicalBoundaryChainOfCube k c hc) = 0 := by
  -- The inclusion of the subspace is injective on normalized chains and carries the chain to the
  -- boundary of `c`, whose boundary vanishes.
  apply NormalizedCubicalChain.map_injective k P.map.hom P.isEmbedding_map.injective m
  rw [← LinearMap.comp_apply, NormalizedCubicalChain.map_boundary, LinearMap.comp_apply,
    map_cubicalBoundaryChainOfCube, map_zero]
  rw [← LinearMap.comp_apply, NormalizedCubicalChain.boundary_boundary, LinearMap.zero_apply]

/-- The boundary of a relative cube, read in the subspace, is killed by every differential of the
normalized cubical chain complex of the subspace. -/
@[simp]
theorem d_cubicalBoundaryChainOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) (j : ℕ) :
    ((normalizedCubicalChainComplex k).obj P.snd).d m j (cubicalBoundaryChainOfCube k c hc) =
      0 := by
  -- Only `d (m + 1) m` can be nonzero; it is the cubical boundary.
  rcases m with _ | m
  · rw [HomologicalComplex.shape _ _ _ (by simp)]
    exact LinearMap.zero_apply _
  · by_cases hj : j = m
    · subst hj
      rw [normalizedCubicalChainComplex_obj_d_apply]
      exact boundary_cubicalBoundaryChainOfCube k c hc
    · rw [HomologicalComplex.shape _ _ _ (by simpa using hj)]
      exact LinearMap.zero_apply _

/-- The boundary of a singular cube `c` of `X` sending the boundary of the cube into `A`, as a
normalized cubical cycle of `A`. -/
def cubicalBoundaryCycleOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    ((normalizedCubicalChainComplex k).obj P.snd).cycles m :=
  HomologicalComplex.moduleCatCyclesMk _ (cubicalBoundaryChainOfCube k c hc) _ rfl
    (d_cubicalBoundaryChainOfCube k c hc _)

@[simp]
theorem iCycles_cubicalBoundaryCycleOfCube {m : ℕ} (c : SingularCube P.fst (m + 1))
    (hc : Set.MapsTo c (Cube.boundary (Fin (m + 1))) (Set.range P.map)) :
    (((normalizedCubicalChainComplex k).obj P.snd).iCycles m).hom
        (cubicalBoundaryCycleOfCube k c hc) = cubicalBoundaryChainOfCube k c hc :=
  HomologicalComplex.iCycles_moduleCatCyclesMk ..

end BoundaryOfCube

/-! ### The relative comparison maps -/

/-- The quotient map from the simplicial singular chains of the ambient space to the relative
singular chains, with its source written as `(singularChains k).obj P.fst`. -/
def singularRelπ (P : TopPair.{u}) :
    (singularChains k).obj P.fst ⟶ P.singularChainComplex (ModuleCat.of k k) :=
  P.singularChainComplexπ _

@[reassoc]
theorem singularRelπ_naturality {P P' : TopPair.{u}} (f : P ⟶ P') :
    (singularChains k).map (Hom.fst f) ≫ singularRelπ k P' =
      singularRelπ k P ≫ P.singularChainComplexMap f (ModuleCat.of k k) :=
  singularChainComplexπ_pair_naturality f _

theorem singularRelπ_hom_ext {P : TopPair.{u}} {T : ChainComplex (ModuleCat.{u} k) ℕ}
    {g g' : P.singularChainComplex (ModuleCat.of k k) ⟶ T}
    (h : singularRelπ k P ≫ g = singularRelπ k P ≫ g') : g = g' :=
  Cofork.IsColimit.hom_ext (P.isColimitCokernelCoforkSingularChainComplex _) h

/-- The comparison map from relative simplicial to relative cubical chains, induced by
`singularToCubical`. -/
def singularToCubicalRel (P : TopPair.{u}) :
    P.singularChainComplex (ModuleCat.of k k) ⟶ P.cubicalChainComplex k :=
  (P.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of k k)).desc
    (CokernelCofork.ofπ ((singularToCubical k).app P.fst ≫ cokernel.π _)
      (((singularToCubical k).naturality_assoc P.map _).trans
        ((congrArg (_ ≫ ·) (cokernel.condition _)).trans comp_zero)))

@[reassoc (attr := simp)]
theorem singularRelπ_singularToCubicalRel (P : TopPair.{u}) :
    singularRelπ k P ≫ singularToCubicalRel k P =
      (singularToCubical k).app P.fst ≫ cokernel.π _ :=
  (P.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of k k)).fac _
    WalkingParallelPair.one

/-- The comparison map from relative cubical to relative simplicial chains, induced by
`cubicalToSingular`. -/
def cubicalToSingularRel (P : TopPair.{u}) :
    P.cubicalChainComplex k ⟶ P.singularChainComplex (ModuleCat.of k k) :=
  cokernel.desc _ ((cubicalToSingular k).app P.fst ≫ P.singularChainComplexπ (ModuleCat.of k k))
    (((cubicalToSingular k).naturality_assoc P.map _).trans
      ((congrArg (_ ≫ ·) (P.chainComplexMap_comp_singularChainComplexπ (ModuleCat.of k k))).trans
        comp_zero))

@[reassoc (attr := simp)]
theorem π_cubicalToSingularRel (P : TopPair.{u}) :
    cokernel.π _ ≫ cubicalToSingularRel k P =
      (cubicalToSingular k).app P.fst ≫ singularRelπ k P :=
  cokernel.π_desc _ _ _

/-- The comparison maps as a morphism of short complexes from the simplicial chain sequence of a
pair to the cubical one. -/
def singularToCubicalShortComplex (P : TopPair.{u}) :
    P.singularChainComplexShortComplex (ModuleCat.of k k) ⟶ P.cubicalChainComplexShortComplex k
    where
  τ₁ := (singularToCubical k).app P.snd
  τ₂ := (singularToCubical k).app P.fst
  τ₃ := singularToCubicalRel k P
  comm₁₂ := ((singularToCubical k).naturality P.map).symm
  comm₂₃ := (singularRelπ_singularToCubicalRel k P).symm

@[simp]
theorem singularToCubicalShortComplex_τ₁ (P : TopPair.{u}) :
    (singularToCubicalShortComplex k P).τ₁ = (singularToCubical k).app P.snd :=
  (rfl)

@[simp]
theorem singularToCubicalShortComplex_τ₃ (P : TopPair.{u}) :
    (singularToCubicalShortComplex k P).τ₃ = singularToCubicalRel k P :=
  (rfl)

/-- The relative comparison maps compose, on relative simplicial chains, to a map chain
homotopic to the identity: the natural homotopy `singularToCubicalCompHomotopy` descends to the
quotient by the chains of the subspace. -/
def singularToCubicalRelCompHomotopy (P : TopPair.{u}) :
    _root_.Homotopy (singularToCubicalRel k P ≫ cubicalToSingularRel k P) (𝟙 _) :=
  _root_.Homotopy.descCokernel (singularToCubicalCompHomotopy k P.fst)
    ((singularChains k).map P.map)
    (singularRelπ k P) (singularRelπ k P)
    (fun n ↦ (toSSetPair.obj P).chainComplex_condition_f (ModuleCat.of k k) n)
    (fun n ↦ (toSSetPair.obj P).isColimitCokernelCoforkChainComplexX (ModuleCat.of k k) n)
    (fun i j ↦ by
      have h : (singularChains k).map P.map ≫ singularRelπ k P = 0 :=
        P.chainComplexMap_comp_singularChainComplexπ _
      rw [← Category.assoc, singularToCubicalCompHomotopy_hom_naturality, Category.assoc,
        ← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f, comp_zero])
    (by
      rw [singularRelπ_singularToCubicalRel_assoc, π_cubicalToSingularRel, Category.assoc])
    (by simp)

/-- **The relative comparison map to cubical chains is a quasi-isomorphism.** -/
instance quasiIso_singularToCubicalRel (P : TopPair.{u}) : QuasiIso (singularToCubicalRel k P) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (singularToCubicalShortComplex k P)
    (P.shortExact_singularChainComplexShortComplex _)
    (shortExact_cubicalChainComplexShortComplex k P)
    (inferInstanceAs (QuasiIso ((singularToCubical k).app P.snd)))
    (inferInstanceAs (QuasiIso ((singularToCubical k).app P.fst)))

/-- The relative comparison map to cubical chains is natural in the pair. -/
@[reassoc]
theorem singularToCubicalRel_naturality {P P' : TopPair.{u}} (f : P ⟶ P') :
    singularToCubicalRel k P ≫ cubicalChainComplexMap k f =
      P.singularChainComplexMap f (ModuleCat.of k k) ≫ singularToCubicalRel k P' := by
  refine singularRelπ_hom_ext k ?_
  rw [singularRelπ_singularToCubicalRel_assoc, π_cubicalChainComplexMap,
    ← (singularToCubical k).naturality_assoc, ← singularRelπ_singularToCubicalRel,
    singularRelπ_naturality_assoc]

/-- **Relative cubical singular homology is relative singular homology.** -/
def singularCubicalHomologyIso (P : TopPair.{u}) (n : ℕ) :
    P.singularHomology (ModuleCat.of k k) n ≅ (P.cubicalChainComplex k).homology n :=
  asIso (HomologicalComplex.homologyMap (singularToCubicalRel k P) n)

@[simp]
theorem singularCubicalHomologyIso_hom (P : TopPair.{u}) (n : ℕ) :
    (singularCubicalHomologyIso k P n).hom =
      HomologicalComplex.homologyMap (singularToCubicalRel k P) n :=
  (rfl)

@[simp]
theorem singularCubicalHomologyIso_inv (P : TopPair.{u}) (n : ℕ) :
    (singularCubicalHomologyIso k P n).inv =
      HomologicalComplex.homologyMap (cubicalToSingularRel k P) n := by
  refine (IsIso.inv_eq_of_hom_inv_id ?_).trans rfl
  rw [← HomologicalComplex.homologyMap_comp, (singularToCubicalRelCompHomotopy k P).homologyMap_eq,
    HomologicalComplex.homologyMap_id]

/-- The relative comparison isomorphism on homology is natural in the pair. -/
@[reassoc]
theorem singularCubicalHomologyIso_hom_naturality {P P' : TopPair.{u}} (f : P ⟶ P') (n : ℕ) :
    (singularCubicalHomologyIso k P n).hom ≫
        HomologicalComplex.homologyMap (cubicalChainComplexMap k f) n =
      P.singularHomologyMap f (ModuleCat.of k k) n ≫ (singularCubicalHomologyIso k P' n).hom := by
  simp only [singularCubicalHomologyIso, asIso_hom, ← HomologicalComplex.homologyMap_comp,
    singularToCubicalRel_naturality]

/-- The inverse of the relative comparison isomorphism on homology is natural in the pair. -/
@[reassoc]
theorem singularCubicalHomologyIso_inv_naturality {P P' : TopPair.{u}} (f : P ⟶ P') (n : ℕ) :
    HomologicalComplex.homologyMap (cubicalChainComplexMap k f) n ≫
        (singularCubicalHomologyIso k P' n).inv =
      (singularCubicalHomologyIso k P n).inv ≫ P.singularHomologyMap f (ModuleCat.of k k) n := by
  rw [Iso.eq_inv_comp, singularCubicalHomologyIso_hom_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The inverse comparison isomorphisms of absolute and relative homology commute with the maps
from absolute to relative homology: an absolute cubical class, read in relative cubical homology
and then in relative singular homology, is its image in absolute singular homology read in
relative singular homology. -/
@[reassoc]
theorem homologyMap_π_comp_singularCubicalHomologyIso_inv (P : TopPair.{u}) (n : ℕ) :
    HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map)) n ≫
        (TopPair.singularCubicalHomologyIso k P n).inv =
      (TauCeti.singularCubicalHomologyIso k P.fst n).inv ≫
        P.singularHomologyπ (ModuleCat.of k k) n := by
  rw [TopPair.singularCubicalHomologyIso_inv, TauCeti.singularCubicalHomologyIso_inv,
    ← HomologicalComplex.homologyMap_comp, π_cubicalToSingularRel,
    HomologicalComplex.homologyMap_comp, singularRelπ]
  -- `P.singularHomologyπ` is, by definition, the map on homology induced by
  -- `P.singularChainComplexπ`.
  rfl

/-- An absolute singular class, read in relative singular homology, is its absolute cubical class
read in relative cubical homology and carried back by the relative comparison. This is the
elementwise form of `TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv`. -/
theorem singularHomologyπ_eq_singularCubicalHomologyIso_inv_homologyMap_apply (P : TopPair.{u})
    (n : ℕ) (c : ((singularChains k).obj P.fst).homology n) :
    P.singularHomologyπ (ModuleCat.of k k) n c =
      (TopPair.singularCubicalHomologyIso k P n).inv
        (HomologicalComplex.homologyMap (cokernel.π ((normalizedCubicalChainComplex k).map P.map))
          n ((TauCeti.singularCubicalHomologyIso k P.fst n).hom c)) := by
  have := congrArg (fun f ↦ f.hom ((TauCeti.singularCubicalHomologyIso k P.fst n).hom c))
    (homologyMap_π_comp_singularCubicalHomologyIso_inv k P n)
  exact (congrArg (P.singularHomologyπ (ModuleCat.of k k) n).hom
    (Iso.hom_inv_id_apply (TauCeti.singularCubicalHomologyIso k P.fst n) c)).symm.trans this.symm

end TopPair

namespace TopPair.Homotopy

variable {k : Type u} [Ring k] {P P' : TopPair.{u}} {f g : P ⟶ P'}

end TopPair.Homotopy
