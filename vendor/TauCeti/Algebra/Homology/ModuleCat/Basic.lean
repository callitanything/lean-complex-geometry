/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/ModuleCat/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Cycles and homology of homological complexes of modules

For a homological complex `K` of modules over a ring, the inclusion of the degree-`n` cycles into
`K.X n` is injective and the class map from the cycles onto the degree-`n` homology is surjective.
These are the elementwise forms of the facts that `K.iCycles n` is a monomorphism and
`K.homologyπ n` is an epimorphism.  Additive maps out of the homology are therefore determined by
their values on classes of cycles (`HomologicalComplex.moduleCat_addMonoidHom_ext_homologyπ`,
`HomologicalComplex.moduleCat_linearMap_ext_homologyπ`).  Dually, the inclusion of the homology
into the opcycles is injective and the projection of `K.X n` onto the opcycles is surjective
(`HomologicalComplex.moduleCat_homologyι_injective`,
`HomologicalComplex.moduleCat_pOpcycles_surjective`).  Chain maps commute with the differentials
and the square of the differential vanishes, on elements (`HomologicalComplex.Hom.comm_apply`,
`HomologicalComplex.d_comp_d_apply`) and as linear maps (`HomologicalComplex.hom_d_comp_hom_d`),
cycles have zero boundary, on elements (`HomologicalComplex.iCycles_d_apply`), and an element
killed by the differential to degree `c.next i` is killed by every differential out of degree `i`
(`HomologicalComplex.d_apply_eq_zero_of_d_next_apply_eq_zero`).  Conversely, an element of
`K.X n` killed by the differential is a cycle, `HomologicalComplex.moduleCatCyclesMk`.  This
constructor directly returns an element of `K.cycles n` for modules over a ring in any universe,
whereas Mathlib's `HomologicalComplex.cyclesMk` returns an element of
`(forget₂ C Ab).obj (K.cycles n)`. In degree zero of a chain complex, every element is a cycle
through `ChainComplex.cycles₀Iso` (`ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply`).
A chain map that is a monomorphism in degree `j` reflects the vanishing of the differential into
degree `j` (`HomologicalComplex.d_apply_eq_zero_of_d_f_apply_eq_zero`).
A linear map into `K.X n` whose values are cycles induces a class map into the homology,
`HomologicalComplex.moduleCatHomologyClass`; it is surjective when every cycle is a value, its
kernel consists of the elements sent to boundaries, and chain maps act on it compatibly.
Consequently, when `K` is the union of subcomplexes `L i`, every homology class of `K` comes from
some `L i` (`HomologicalComplex.exists_homologyMap_eq_of_injective`), and a class of `L i` that
vanishes in `K` already vanishes in a larger subcomplex containing every boundary it needs
(`HomologicalComplex.exists_homologyMap_eq_zero_of_injective`).  Two cycles whose difference
is a boundary have the same homology class
(`HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d`); conversely, cycles with the same
class differ by the boundary of an element of degree `c.prev n`
(`HomologicalComplex.moduleCat_homologyπ_eq_iff`), and a cycle has zero homology class exactly
when it is a boundary (`HomologicalComplex.moduleCat_homologyπ_eq_zero_iff`); where no
differential enters, such as in degree zero of a cochain complex, a cycle with zero class is zero
(`HomologicalComplex.moduleCat_eq_zero_of_homologyπ_eq_zero`).
In the explicit homology `ker d ⧸ range d` of the short complex `K.sc' i n k`, the class of a
cycle is the quotient class of its underlying element
(`HomologicalComplex.moduleCatHomologyIso_homologyIsoSc'_homologyπ`).
When the homology is finitely generated, finitely many cycles generate all cycles modulo
boundaries (`HomologicalComplex.exists_fin_moduleCat_cycles_generating`).
Cycles are elements of the kernel of the outgoing differential
(`HomologicalComplex.moduleCatCyclesToKer`), that kernel has a homology class map
(`HomologicalComplex.moduleCatKerHomologyClass`), surjective and compatible with chain maps
(`HomologicalComplex.homologyMap_moduleCatKerHomologyClass`), and the image of the incoming
differential, the kernel and the homology form an exact sequence
(`HomologicalComplex.exact_inclusion_moduleCatKerHomologyClass`). So the homology vanishes where
the outgoing differential is injective (`HomologicalComplex.isZero_homology_of_injective_d`), and
it is linearly equivalent to the target of any surjective linear map on that kernel which vanishes
exactly on the image of the incoming differential
(`HomologicalComplex.homologyLinearEquivOfSurjective`). For instance, when no differential enters
and the outgoing one vanishes exactly on the antidiagonal `{(a, -a)}` of a term `M × M`, the
homology is `M` (`HomologicalComplex.homologyLinearEquivOfAddEqZero`).
Given concrete cocycle and coboundary submodules identified with the terms of a cochain complex,
`HomologicalComplex.moduleCatCohomologyClassOfIso` specializes this class map to the cocycles,
with its surjectivity and its kernel described by the coboundaries.  When the differential is a
linear map `δ` under these identifications, the kernels of `δ` and the coboundaries `0, im δ, …`
satisfy the hypotheses of this construction (`HomologicalComplex.moduleCat_d_inv_eq_zero_iff`,
`HomologicalComplex.moduleCat_mem_iff_exists_d_eq_inv`).  Dually, for a chain complex indexed by
`ℕ` whose terms are identified with submodules `D q` of a module `M` and whose differential is
the restriction of an endomorphism `δ` of `M`, the cycles `D q ⊓ ker δ` have a class map
(`HomologicalComplex.moduleCatHomologyClassOfSubmodule`) whose kernel is `δ (D (q + 1))`, onto
when `δ` kills `D 0`, and the homology is the target of any surjective linear map on these cycles
with the same kernel (`HomologicalComplex.homologyLinearEquivOfSubmodule`).  A complex of
modules is exact in a degree exactly when the image of the incoming differential is the kernel of
the outgoing one (`HomologicalComplex.exactAt_iff_range_eq_ker`). At a degree where the complex is
exact, the image of the incoming differential, the term and the image of the outgoing differential
form a short exact sequence (`HomologicalComplex.exact_subtype_rangeRestrict`). Linear equivalences
intertwining two differentials up to a unit identify their images and kernels
(`HomologicalComplex.range_d_eq_map_of_linearEquiv`,
`HomologicalComplex.ker_d_eq_map_of_linearEquiv`), restrict to an equivalence of the images
(`HomologicalComplex.boundaryEquivOfLinearEquiv`), and transfer exactness
(`HomologicalComplex.exactAt_iff_of_linearEquiv`).
A chain map restricts to a map between the images of the differentials
(`HomologicalComplex.Hom.boundaryMap`), functorially in the chain map
(`HomologicalComplex.Hom.boundaryMap_comp`), zero on the image of a zero differential
(`HomologicalComplex.Hom.boundaryMap_eq_zero`), injective where the chain map is, and surjective
where the chain map is surjective in the source degree
(`HomologicalComplex.Hom.boundaryMap_surjective`); for a degreewise short exact sequence of
complexes whose third term is exact, these maps form a sequence exact in the middle
(`HomologicalComplex.Hom.exact_boundaryMap`). More generally, without exactness of the third term,
a chain map restricts from the preimage of the target boundaries
(`HomologicalComplex.Hom.comapBoundaryMap`), and at a degree where `K ⟶ L ⟶ M` is exact,
`HomologicalComplex.Hom.comapBoundaryMap` and `HomologicalComplex.Hom.boundaryMap` form an exact
pair (`HomologicalComplex.Hom.exact_comapBoundaryMap_boundaryMap`).  A chain map of complexes of
modules that acts by a scalar on the degree-`n` term acts by the same scalar on the degree-`n`
homology (`HomologicalComplex.homologyMap_apply_eq_smul`).  Powers of a chain endomorphism act
degreewise and on homology as the powers of its components (`HomologicalComplex.moduleCat_pow_f`,
`HomologicalComplex.moduleCat_homologyMap_pow`).  Cycles and homology in a degree
whose term is finite are finite (`HomologicalComplex.finite_cycles`,
`HomologicalComplex.finite_homology`). For a retract `L` of `K`, the inclusion `L ⟶ K` induces an
injection on homology and the retraction `K ⟶ L` a surjection
(`CategoryTheory.Retract.homologyMap_i_injective`,
`CategoryTheory.Retract.homologyMap_r_surjective`), and the inclusion and the idempotent
`K ⟶ L ⟶ K` induce maps on homology with the same image
(`CategoryTheory.Retract.range_homologyMap_i_eq_range_homologyMap_comp`).  A family of chain
endomorphisms that is locally nilpotent on the degree-`n` term is locally nilpotent on the
degree-`n` homology
(`HomologicalComplex.iSup_wordKer_homologyMap_eq_top`), since the homology is a quotient of the
cycles, a submodule of the term.
For a chain map `φ : L ⟶ K` injective in degree `c.next n`, the class of a cycle `z` of `K`
comes from `L` exactly when `z` differs from an element of the image of `φ` by a boundary
(`HomologicalComplex.moduleCat_homologyπ_mem_range_homologyMap_iff`).

For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes of modules, the maps are degreewise
injective, exact and surjective (`CategoryTheory.ShortComplex.ShortExact.moduleCat_injective_f_f`,
`CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_f_f`,
`CategoryTheory.ShortComplex.ShortExact.moduleCat_surjective_g_f`), and the connecting map
sends the class of a cycle of `X₃` with lift `x₂` to the class of the cycle of `X₁` mapping to
`d x₂` (`CategoryTheory.ShortComplex.ShortExact.moduleCat_δ_homologyπ`). Conversely, if a cycle
`z₁` of `X₁` represents the image of a class `x₃` under the connecting map, then `x₃` is
represented by the image of an element `x₂` of `X₂` whose differential is exactly the image of
`z₁` (`CategoryTheory.ShortComplex.ShortExact.moduleCat_exists_d_eq_of_δ_eq`), and such `x₂` is
unique up to boundaries and images of cycles of `X₁`
(`CategoryTheory.ShortComplex.ShortExact.moduleCat_exists_sub_eq_d_add`). For the chains of a
pair of spaces, this produces chains relative to a subspace with a prescribed boundary in the
subspace, such as fundamental chains of a manifold with boundary.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

/-- Homology maps commute with the class map from cycles, on elements of complexes of modules.

Not `@[simp]`: it would make the existing simp lemmas
`ChainComplex.homologyMap_linearYonedaObjMap_homologyπ_apply` and
`TopCat.singularCohomologyMap_homologyπ_constSingularCocycle` fail `simpNF`. -/
theorem moduleCat_homologyMap_homologyπ {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L) (i : ι) (x : K.cycles i) :
    homologyMap φ i (K.homologyπ i x) = L.homologyπ i (cyclesMap φ i x) := by
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply]

/-- In a complex of modules the differential of a differential vanishes, on elements. -/
theorem d_comp_d_apply {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat R) c) (i j l : ι) (x : K.X i) :
    K.d j l (K.d i j x) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
  rfl

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat R) c) (n : ι)

section BoundaryMap

variable {K L M : HomologicalComplex (ModuleCat R) c}

end BoundaryMap

/-- The inclusion of the degree-`n` cycles of a homological complex of modules into its degree-`n`
term is injective. -/
lemma moduleCat_iCycles_injective : Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The class map from the degree-`n` cycles of a homological complex of modules onto its
degree-`n` homology is surjective. -/
lemma moduleCat_homologyπ_surjective : Function.Surjective (K.homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The differential out of degree `n` of a complex of modules kills every cycle of degree `n`, on
elements. -/
@[simp]
lemma moduleCat_d_iCycles_apply (m : ι) (z : K.cycles n) : K.d n m (K.iCycles n z) = 0 := by
  rw [← ModuleCat.comp_apply, K.iCycles_d]
  rfl

/-- The underlying element of the cycle `K.toCycles m n y` is the image `K.d m n y`, on
elements of complexes of modules. -/
@[simp]
lemma moduleCat_iCycles_toCycles_apply (m : ι) (y : K.X m) :
    K.iCycles n (K.toCycles m n y) = K.d m n y := by
  rw [← ModuleCat.comp_apply, toCycles_i]

/-- A chain map of complexes of modules acts on cycles as it does on the underlying elements. -/
@[simp]
lemma moduleCat_iCycles_cyclesMap_apply {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (z : K.cycles n) : L.iCycles n (cyclesMap φ n z) = φ.f n (K.iCycles n z) := by
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]

variable {n} in
/-- A degree-`n` cycle of a homological complex of modules has zero homology class exactly when it
is a boundary, the image of an element of the term of degree `c.prev n`. -/
lemma moduleCat_homologyπ_eq_zero_iff {m : ι} (hm : c.prev n = m) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ y : K.X m, K.toCycles m n y = z := by
  refine ⟨(ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles m n) (K.homologyπ n) (K.toCycles_comp_homologyπ m n))
    (K.homologyIsCokernel m n hm)) z, ?_⟩
  rintro ⟨y, rfl⟩
  rw [← ModuleCat.comp_apply, toCycles_comp_homologyπ]
  rfl

variable {n} in
/-- Two degree-`n` cycles of a complex of modules have the same homology class exactly when the
difference of their underlying elements is a boundary, the image of an element of the term of
degree `c.prev n`. -/
lemma moduleCat_homologyπ_eq_iff {m : ι} (hm : c.prev n = m) (z w : K.cycles n) :
    K.homologyπ n z = K.homologyπ n w ↔ ∃ y : K.X m, K.d m n y = K.iCycles n z - K.iCycles n w := by
  rw [← sub_eq_zero, ← map_sub, K.moduleCat_homologyπ_eq_zero_iff hm]
  refine exists_congr fun y ↦ ?_
  rw [← (K.moduleCat_iCycles_injective n).eq_iff, map_sub, moduleCat_iCycles_toCycles_apply]

variable {n} in
/-- An element `x` of `K.X n` killed by the differential `K.d n m` out of degree `n`, as a cycle
of degree `n`. -/
noncomputable def moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨x, by subst hm; exact hx⟩

/-- The cycle `K.moduleCatCyclesMk x m hm hx` has underlying element `x`. -/
@[simp]
lemma iCycles_moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.iCycles n (K.moduleCatCyclesMk x m hm hx) = x :=
  (K.sc n).moduleCatCyclesIso_inv_iCycles_apply _

section HomologyClass

variable {n} {m : ι} (hm : c.next n = m) {Z : Type*} [AddCommGroup Z] [Module R Z]
  (j : Z →ₗ[R] K.X n) (hj : ∀ z, K.d n m (j z) = 0)

/-- The homology class map of a linear map `j` into the degree-`n` term of a complex of modules
whose values are cycles. The source of `j` need not be a submodule of a module identified with the
term, so subcomplexes are covered. -/
noncomputable def moduleCatHomologyClass : Z →ₗ[R] K.homology n :=
  (K.homologyπ n).hom ∘ₗ (K.sc n).moduleCatCyclesIso.inv.hom ∘ₗ
    j.codRestrict _ fun z ↦ by subst hm; exact hj z

/-- The class of `z` is the homology class of the cycle `j z`. -/
lemma moduleCatHomologyClass_apply (z : Z) :
    K.moduleCatHomologyClass hm j hj z =
      K.homologyπ n (K.moduleCatCyclesMk (j z) m hm (hj z)) :=
  (rfl)

/-- If every degree-`n` cycle is a value of `j`, then every homology class is the class of an
element. -/
lemma moduleCatHomologyClass_surjective (h : ∀ x : K.X n, K.d n m x = 0 → ∃ z, j z = x) :
    Function.Surjective (K.moduleCatHomologyClass hm j hj) := by
  intro x
  obtain ⟨y, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  obtain ⟨z, hz⟩ := h (K.iCycles n y) <| by
    subst hm
    exact K.moduleCat_d_iCycles_apply n _ y
  refine ⟨z, ?_⟩
  rw [moduleCatHomologyClass_apply]
  congr 1
  apply K.moduleCat_iCycles_injective n
  rw [iCycles_moduleCatCyclesMk, hz]

/-- The class of `z` vanishes exactly when `j z` is a boundary, the image of an element of the
term of degree `c.prev n`. -/
lemma moduleCatHomologyClass_eq_zero_iff {p : ι} (hp : c.prev n = p) (z : Z) :
    K.moduleCatHomologyClass hm j hj z = 0 ↔ ∃ y : K.X p, K.d p n y = j z := by
  rw [moduleCatHomologyClass_apply, ← map_zero (K.homologyπ n).hom,
    K.moduleCat_homologyπ_eq_iff hp, iCycles_moduleCatCyclesMk, map_zero, sub_zero]

variable {K} in
/-- A chain map `φ` sends the class of `z` to the class of `g z` when it carries `j z` to
`j' (g z)`. -/
lemma homologyMap_moduleCatHomologyClass {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    {Z' : Type*} [AddCommGroup Z'] [Module R Z'] (j' : Z' →ₗ[R] L.X n)
    (hj' : ∀ z, L.d n m (j' z) = 0) (g : Z →ₗ[R] Z') (h : ∀ z, φ.f n (j z) = j' (g z)) (z : Z) :
    homologyMap φ n (K.moduleCatHomologyClass hm j hj z) =
      L.moduleCatHomologyClass hm j' hj' (g z) := by
  rw [moduleCatHomologyClass_apply, moduleCatHomologyClass_apply, ← ModuleCat.comp_apply,
    homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply L.moduleCat_iCycles_injective n
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk,
    iCycles_moduleCatCyclesMk, h]

end HomologyClass

section KerHomologyClass

variable {n} {m : ι} (hm : c.next n = m)

variable {p : ι} (hp : c.prev n = p) {N : Type*} [AddCommGroup N] [Module R N]
  (ψ : LinearMap.ker (K.d n m).hom →ₗ[R] N) (hψ : Function.Surjective ψ)
  (hker : ∀ z, ψ z = 0 ↔ (z : K.X n) ∈ LinearMap.range (K.d p n).hom)

variable {M : Type*} [AddCommGroup M] [Module R M] (e : K.X n ≃ₗ[R] M × M)
  (he : ∀ x, K.d n m x = 0 ↔ (e x).1 + (e x).2 = 0) (h₀ : K.d p n = 0)

end KerHomologyClass

section CochainPresentation

variable (K : CochainComplex (ModuleCat R) ℕ)
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
variable (Z B : ∀ n, Submodule R (V n))
variable (e : ∀ n, K.X n ≅ ModuleCat.of R (V n))
variable (hZ : ∀ (n : ℕ) (z : V n),
  z ∈ Z n ↔ K.d n (n + 1) ((e n).inv z) = 0)
variable (hB : ∀ (n : ℕ) (z : V n),
  z ∈ B n ↔ ∃ y : K.X ((ComplexShape.up ℕ).prev n),
    K.d ((ComplexShape.up ℕ).prev n) n y = (e n).inv z)

section Differential

variable {V e} (δ : ∀ n, V n →ₗ[R] V (n + 1))
  (hδ : ∀ n, K.d n (n + 1) ≫ (e (n + 1)).hom = (e n).hom ≫ ModuleCat.ofHom (δ n))
include hδ

end Differential

include hB

end CochainPresentation

section ChainPresentation

variable (K : ChainComplex (ModuleCat R) ℕ) {M : Type*} [AddCommGroup M] [Module R M]
  {D : ℕ → Submodule R M} (e : ∀ q, K.X q ≃ₗ[R] D q) (δ : M →ₗ[R] M)
  (hd : ∀ (q : ℕ) (x : K.X (q + 1)), (e q (K.d (q + 1) q x) : M) = δ (e (q + 1) x))
include hd

variable (h₀ : ∀ x ∈ D 0, δ x = 0)
include h₀

variable {q : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
  (ψ : ↥(D q ⊓ LinearMap.ker δ) →ₗ[R] N) (hψ : Function.Surjective ψ)
  (hker : ∀ z, ψ z = 0 ↔ ∃ b ∈ D (q + 1), δ b = z)

end ChainPresentation

variable {n} in
/-- Two degree-`n` cycles of a complex of modules whose difference is a boundary have the same
homology class. -/
lemma moduleCat_homologyπ_eq_of_iCycles_sub_eq_d {z w : K.cycles n} {m : ι} (b : K.X m)
    (h : K.iCycles n z - K.iCycles n w = K.d m n b) : K.homologyπ n z = K.homologyπ n w := by
  have hb : z - w = K.toCycles m n b := K.moduleCat_iCycles_injective n <| by
    rw [map_sub, h, moduleCat_iCycles_toCycles_apply]
  rw [← sub_eq_zero, ← map_sub, hb, ← ModuleCat.comp_apply, toCycles_comp_homologyπ]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

variable {K} in
/-- A chain map of complexes of modules sends the class of a cycle to the class of its image. -/
lemma homologyMap_homologyπ_moduleCatCyclesMk {L : HomologicalComplex (ModuleCat R) c}
    (φ : K ⟶ L) {n : ι} (x : K.X n) (m : ι) (hm : c.next n = m) (hx : K.d n m x = 0) :
    (homologyMap φ n).hom ((K.homologyπ n).hom (K.moduleCatCyclesMk x m hm hx)) =
      (L.homologyπ n).hom (L.moduleCatCyclesMk ((φ.f n).hom x) m hm
        (by rw [Hom.comm_apply, hx, map_zero])) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homologyπ_naturality, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  congr 1
  apply L.moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, iCycles_moduleCatCyclesMk]

/-- Components of a biproduct cochain lift have the prescribed coboundaries and difference. -/
lemma moduleCat_exists_components_of_biprod_lift {R : Type*} [Ring R]
    {A B C D : CochainComplex (ModuleCat R) ℕ}
    (r : A ⟶ C) (b : A ⟶ D) (t : C ⟶ B) (l : D ⟶ B)
    (p : ℕ) (x : (C ⊞ D).X p) (z : A.X (p + 1)) (a : B.X p)
    (hx : ((C ⊞ D).d p (p + 1)).hom x = ((biprod.lift r b).f (p + 1)).hom z)
    (ha : ((biprod.desc t (-l)).f p).hom x = a) :
    ∃ (u : C.X p) (v : D.X p),
      (C.d p (p + 1)).hom u = (r.f (p + 1)).hom z ∧
      (D.d p (p + 1)).hom v = (b.f (p + 1)).hom z ∧
      (t.f p).hom u - (l.f p).hom v = a := by
  refine ⟨((biprod.fst : C ⊞ D ⟶ C).f p).hom x,
    ((biprod.snd : C ⊞ D ⟶ D).f p).hom x, ?_, ?_, ?_⟩
  · have h := congrArg (((biprod.fst : C ⊞ D ⟶ C).f (p + 1)).hom) hx
    simpa only [← ConcreteCategory.comp_apply, ← HomologicalComplex.Hom.comm,
      ← HomologicalComplex.comp_f, biprod.lift_fst] using h
  · have h := congrArg (((biprod.snd : C ⊞ D ⟶ D).f (p + 1)).hom) hx
    simpa only [← ConcreteCategory.comp_apply, ← HomologicalComplex.Hom.comm,
      ← HomologicalComplex.comp_f, biprod.lift_snd] using h
  · simpa only [biprod.desc_eq, Preadditive.comp_neg, ← sub_eq_add_neg,
      HomologicalComplex.sub_f_apply, ModuleCat.hom_sub, LinearMap.sub_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using ha


end HomologicalComplex

namespace HomologicalComplex

/-! ### Linear equivalences intertwining the differentials up to a unit -/

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {C D : HomologicalComplex (ModuleCat R) c}

end HomologicalComplex

namespace ChainComplex

end ChainComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat R) c)} (hS : S.ShortExact)

/-- **The connecting map of a short exact sequence of complexes of modules, on classes.** Let `z₃`
be a cycle of `S.X₃` in degree `i`, `x₂` an element of `S.X₂` in degree `i` lifting it, and `z₁` a
cycle of `S.X₁` in degree `j` whose image in `S.X₂` is the differential of `x₂`.  Then the
connecting map sends the class of `z₃` to the class of `z₁`. -/
theorem moduleCat_δ_homologyπ (i j : ι) (hij : c.Rel i j) (z₃ : S.X₃.cycles i) (x₂ : S.X₂.X i)
    (hx₂ : (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃) (z₁ : S.X₁.cycles j)
    (hz₁ : (S.f.f j).hom ((S.X₁.iCycles j).hom z₁) = (S.X₂.d i j).hom x₂) :
    (hS.δ i j hij).hom ((S.X₃.homologyπ i).hom z₃) = (S.X₁.homologyπ j).hom z₁ := by
  have hd₃ : (S.X₃.d i j).hom ((S.X₃.iCycles i).hom z₃) = 0 := by
    exact S.X₃.moduleCat_d_iCycles_apply i j z₃
  -- Mathlib's computation of the connecting map, for the cycle `iCycles z₃` and the lift `x₂`.
  have key := hS.δ_apply i j hij ((S.X₃.iCycles i).hom z₃) hd₃ x₂ hx₂
    ((S.X₁.iCycles j).hom z₁) hz₁ (c.next j) rfl
  -- The cycles built by `cyclesMk` from `iCycles z₃` and `iCycles z₁` are `z₃` and `z₁`.
  have h₃ : S.X₃.cyclesMk ((S.X₃.iCycles i).hom z₃) j (c.next_eq' hij) hd₃ = z₃ :=
    S.X₃.moduleCat_iCycles_injective i
      (HomologicalComplex.i_cyclesMk (C := ModuleCat R) S.X₃ _ j (c.next_eq' hij) hd₃)
  have h₁ : S.X₁.cyclesMk ((S.X₁.iCycles j).hom z₁) (c.next j) rfl
      (hS.d_eq_zero_of_f_eq_d_apply i j x₂ _ hz₁ _) = z₁ :=
    S.X₁.moduleCat_iCycles_injective j
      (HomologicalComplex.i_cyclesMk (C := ModuleCat R) S.X₁ _ (c.next j) rfl _)
  rw [h₃, h₁] at key
  exact key

/-- **Lifting a class along a prescribed boundary.** Let `x₃` be a degree-`i` homology class of
`S.X₃` and `z₁` a degree-`j` cycle of `S.X₁` whose class is the image of `x₃` under the connecting
map. Then some element `x₂` of `S.X₂` in degree `i` has differential the image of `z₁`, and maps
onto a cycle of `S.X₃` representing `x₃`. This is the converse of `moduleCat_δ_homologyπ`: the
boundary of the lift is prescribed on the nose, not only up to a boundary. -/
theorem moduleCat_exists_d_eq_of_δ_eq (i j : ι) (hij : c.Rel i j) (x₃ : S.X₃.homology i)
    (z₁ : S.X₁.cycles j) (h : (hS.δ i j hij).hom x₃ = (S.X₁.homologyπ j).hom z₁) :
    ∃ (x₂ : S.X₂.X i) (z₃ : S.X₃.cycles i),
      (S.X₂.d i j).hom x₂ = (S.f.f j).hom ((S.X₁.iCycles j).hom z₁) ∧
        (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃ ∧ (S.X₃.homologyπ i).hom z₃ = x₃ := by
  have hSi := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS i
  have hSj := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS j
  have : Epi (S.g.f i) := hSi.epi_g
  have : Mono (S.f.f j) := hSj.mono_f
  -- Represent `x₃` by a cycle `z₃` and lift it to `y₂` in `S.X₂`.
  obtain ⟨z₃, rfl⟩ := S.X₃.moduleCat_homologyπ_surjective i x₃
  obtain ⟨y₂, hy₂⟩ := (ModuleCat.epi_iff_surjective (S.g.f i)).1 inferInstance
    ((S.X₃.iCycles i).hom z₃)
  -- The differential of `y₂` dies in `S.X₃`, so it comes from an element `y₁` of `S.X₁`.
  have hdy₂ : (S.g.f j).hom ((S.X₂.d i j).hom y₂) = 0 := by
    rw [← HomologicalComplex.Hom.comm_apply, hy₂, ← ModuleCat.comp_apply,
      HomologicalComplex.iCycles_d]
    simp
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : S.X₁.X j, (S.f.f j).hom y₁ = (S.X₂.d i j).hom y₂ :=
    (ShortComplex.moduleCat_exact_iff _).1 hSj.exact _ hdy₂
  have hdy₁ : (S.X₁.d j (c.next j)).hom y₁ = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply i j y₂ y₁ hy₁ _
  -- By `moduleCat_δ_homologyπ`, `z₁` and `y₁` are homologous: `z₁ - y₁ = d b`.
  have hδ := hS.moduleCat_δ_homologyπ i j hij z₃ y₂ hy₂
    (S.X₁.moduleCatCyclesMk y₁ (c.next j) rfl hdy₁)
    (by rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; exact hy₁)
  rw [h] at hδ
  obtain ⟨b, hb'⟩ := (S.X₁.moduleCat_homologyπ_eq_iff (c.prev_eq' hij) _ _).1 hδ
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk] at hb'
  -- Correct the lift by the image of `b`.
  refine ⟨y₂ + (S.f.f i).hom b, z₃, ?_, ?_, rfl⟩
  · rw [map_add, ← hy₁, HomologicalComplex.Hom.comm_apply, hb', map_sub, add_sub_cancel]
  · rw [map_add, hy₂, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, S.zero]
    simp

end CategoryTheory.ShortComplex.ShortExact
