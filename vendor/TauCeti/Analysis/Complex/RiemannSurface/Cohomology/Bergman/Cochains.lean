/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/RiemannSurface/Cohomology/Bergman/Cochains.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Restriction
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
public import TauCeti.Topology.VectorBundle.Trivialization
public import TauCeti.Topology.OpenPartialHomeomorph.ChartOpens
public import TauCeti.Topology.Sheaves.Cech.Cocycle.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Square-integrable holomorphic Čech cochains on a Riemann surface

Let `X` be a Riemann surface with a finite family of holomorphic charts `e i` and opens
`W i ⊆ (e i).source`. A holomorphic Čech one-cochain of the cover `W` assigns to every ordered
pair `(i, j)`, repetitions allowed, a holomorphic function on `W i ∩ W j`. Reading it in the
first chart `e i` gives a holomorphic function on the plane open
`(e i).imageOpens (W i ⊓ W j) = e i (W i ∩ W j)`. The square-integrable ones form the
Bergman space of that plane open, and the finite product of these Bergman spaces is the Banach
space of square-integrable one-cochains. Zero-cochains are read in the chart of their index.

The cochain spaces and their cocycle conditions are stated for coordinates in local frames of a
line bundle: overlap scalars `g i j : X → ℂ` convert coordinates in the frame of `j` into the frame
of `i` on `W i ∩ W j`, and a component indexed by `(i, j)` is read in the frame of `i`. The
structure sheaf `𝒪` is the case `g = 1`. No regularity of `g` is needed, because all conditions
are point evaluations.

* A coordinate change need not preserve Lebesgue measure, and the hypotheses here do not guarantee
  that the Čech differential is a bounded map between the chart-read Bergman products. The cocycle
  condition is therefore stated as the vanishing of continuous point evaluations
  (`WeightedBergmanSpace.evalCLM`) on triple overlaps, which needs no such bound; `cocycles₁` is
  closed and complete.
* For a smaller family `W' i ⊆ W i` with the same charts, componentwise Bergman restriction
  (`BergmanSpace.restrictPi`, `BergmanSpace.restrictPi₂`) preserves cocycles and is a compact
  operator when every `closure (W' i)` is compact and lies in `W i`
  (`isCompactOperator_restrictCocycles₁`).
* For three nested families `W'' ≤ W' ≤ W` with the same charts, `compatibleTriples` is the space of
  `(ξ, ξ', η)`, with `ξ` and `ξ'` square-integrable cocycles on `W` and `W'` and `η` a
  square-integrable zero-cochain on `W''`, such that `ξ' = ξ + δη` on `W''`. The Čech coboundary
  converts `ηⱼ` into the frame of `i`: in chart coordinates `(δη)ᵢⱼ` is
  `g i j x * ηⱼ (e j x) - ηᵢ (e i x)`, which is `ηⱼ - ηᵢ` for `g = 1`. It is closed, hence
  complete (`isClosed_compatibleTriples`).

For the structure sheaf, these spaces are realized with its native holomorphic sections.

* `chartSection` sends a Bergman class read in a chart to the native section of the structure sheaf
  with the same values; it is complex linear and injective. `toSections₀` and `toSections₁` are the
  resulting injective realizations of cochains as families of native sections.
* For `g = 1`, membership in `cocycles₁` is the native cocycle identity of section values
  (`mem_cocycles₁_iff_toSections₁`), restriction is the native restriction of sections
  (`toSections₁_restrictCochains₁`), and membership in `compatibleTriples` is the native
  coboundary identity (`mem_compatibleTriples_iff_toSections`).

For a holomorphic line bundle with any normed rank-one model, actual holomorphic frames and
scalar model coordinates give the injective realizations `toBundleSections₀` and
`toBundleSections₁`. Their native cocycle and coboundary identities use the actual
`Bundle.Trivialization.scalarCoordChange` factors and native presheaf restrictions; in
particular a realized one-cochain is a native Čech cocycle exactly when it lies in `cocycles₁`
(`toBundleSections₁_mem_cocycles₁_iff`).
`Bundle.Trivialization.bergmanRestriction` reads a section on a larger open as a Bergman class
only after compact shrinking; `bundleSections₁ToBergman` shrinks both overlap indices. The
round trips recover restrictions. No unbounded frame change is asserted to induce a Bergman
isomorphism, and no arbitrary section is asserted to be square-integrable up to the boundary
of its original domain.

The continuous linear `outerProjection` and `middleProjection` retain the outer and the middle
cocycle of a compatible triple.
Compact holomorphic realization identifies functions and cocycles with their native Bergman
classes. `Bergman.Lifting` proves surjectivity and uniform bounded lifting of the middle projection.
These Banach spaces and compact restrictions enter the analytic finiteness argument for `H¹`.

## References

* O. Forster, *Lectures on Riemann Surfaces*, GTM 81, §14.
* J. Wehler, *Riemann Surfaces*, lecture notes, LMU München, 2019, Chapter 7.
-/

public noncomputable section

open CategoryTheory Metric Opposite Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

open OpenPartialHomeomorph (closure_imageOpens_subset imageOpens_mono isCompact_closure_imageOpens
  map_mem_imageOpens mem_imageOpens)

/-! ### Square-integrable cochains of a chart family -/

namespace ChartBergman

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {e : ι → OpenPartialHomeomorph X ℂ}
  {W W' W'' : ι → Opens X}

/-- Overlaps `W i ⊓ W j` lie in the source of the first chart. -/
theorem inf_subset_source (hW : ∀ i, (W i : Set X) ⊆ (e i).source) (i j : ι) :
    ((W i ⊓ W j : Opens X) : Set X) ⊆ (e i).source :=
  fun _ hx ↦ hW i hx.1

/-- A smaller family lies in the chart sources. -/
theorem subset_source_of_le (hW : ∀ i, (W i : Set X) ⊆ (e i).source) (h : ∀ i, W' i ≤ W i)
    (i : ι) : (W' i : Set X) ⊆ (e i).source :=
  (SetLike.coe_subset_coe.2 (h i)).trans (hW i)

/-- The projection of a one-cochain to its component on the overlap `W i ⊓ W j`. -/
def proj₁ (i j : ι) :
    ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) →L[ℂ]
      bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j)) :=
  (ContinuousLinearMap.proj (φ := fun j ↦ bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) j).comp
    (ContinuousLinearMap.proj
      (φ := fun i ↦ (j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) i)

@[simp]
theorem proj₁_apply (ξ : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) (i j : ι) :
    proj₁ i j ξ = ξ i j := (rfl)

variable (g : ι → ι → X → ℂ) (hW : ∀ i, (W i : Set X) ⊆ (e i).source)

/-- The Čech coboundary `ξⱼₖ - ξᵢₖ + ξᵢⱼ` of a one-cochain at a point `x` of a triple overlap, in
the frame of `i`: each component is evaluated in its own first chart, and the component `ξⱼₖ`,
read in the frame of `j`, is converted by the factor `g i j x`. -/
private def cocycleEval (i j k : ι) {x : X} (hx : x ∈ W i ⊓ W j ⊓ W k) :
    ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) →L[ℂ] ℂ :=
  g i j x • (WeightedBergmanSpace.evalCLM
      (map_mem_imageOpens (hW j hx.1.2) (V := W j ⊓ W k) ⟨hx.1.2, hx.2⟩)).comp (proj₁ j k) -
    (WeightedBergmanSpace.evalCLM
      (map_mem_imageOpens (hW i hx.1.1) (V := W i ⊓ W k) ⟨hx.1.1, hx.2⟩)).comp (proj₁ i k) +
    (WeightedBergmanSpace.evalCLM (map_mem_imageOpens (hW i hx.1.1) hx.1)).comp (proj₁ i j)

/-- The square-integrable holomorphic Čech one-cocycles of the chart family, for the overlap
scalars `g`. -/
def cocycles₁ : Submodule ℂ ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) :=
  ⨅ (i) (j) (k) (x) (hx : x ∈ W i ⊓ W j ⊓ W k),
    LinearMap.ker (cocycleEval g hW i j k hx : _ →ₗ[ℂ] ℂ)

/-- A cochain is a cocycle when its chart-read representatives satisfy the Čech cocycle identity,
in the frame of the first index, at every point of every triple overlap. -/
theorem mem_cocycles₁_iff {ξ : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))} :
    ξ ∈ cocycles₁ g hW ↔ ∀ i j k, ∀ x ∈ W i ⊓ W j ⊓ W k,
      g i j x * WeightedBergmanSpace.representative (ξ j k) (e j x) -
          WeightedBergmanSpace.representative (ξ i k) (e i x) +
        WeightedBergmanSpace.representative (ξ i j) (e i x) = 0 := by
  simp [cocycles₁, cocycleEval]

/-- Square-integrable cocycles form a closed subspace: they are cut out by continuous point
evaluations, so no bound on the coboundary map between different charts is needed. -/
theorem isClosed_cocycles₁ :
    IsClosed (cocycles₁ g hW :
      Set ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j)))) := by
  simp only [cocycles₁, Submodule.coe_iInf]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ (cocycleEval g hW i j k hx).isClosed_ker

instance completeSpace_cocycles₁ : CompleteSpace (cocycles₁ g hW) :=
  (isClosed_cocycles₁ g hW).completeSpace_coe

/-! ### Restriction to a smaller family in the same charts -/

/-- Componentwise restriction of one-cochains to a smaller family in the same charts. -/
def restrictCochains₁ (h : ∀ i, W' i ≤ W i) :
    ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) →L[ℂ]
      ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W' i ⊓ W' j))) :=
  BergmanSpace.restrictPi₂ fun i j ↦ imageOpens_mono (inf_le_inf (h i) (h j))

omit g hW in
@[simp]
theorem restrictCochains₁_apply (h : ∀ i, W' i ≤ W i)
    (ξ : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) (i j : ι) :
    restrictCochains₁ h ξ i j = BergmanSpace.restrict (imageOpens_mono (inf_le_inf (h i) (h j)))
      (ξ i j) :=
  BergmanSpace.restrictPi₂_apply _ ξ i j

/-- Restricting a cocycle to a smaller family in the same charts gives a cocycle. -/
theorem restrictCochains₁_mem_cocycles₁ (h : ∀ i, W' i ≤ W i) {ξ} (hξ : ξ ∈ cocycles₁ g hW) :
    restrictCochains₁ h ξ ∈ cocycles₁ g (subset_source_of_le hW h) := by
  rw [mem_cocycles₁_iff] at hξ ⊢
  intro i j k x hx
  have hjk := map_mem_imageOpens (hW j (h j hx.1.2)) (V := W' j ⊓ W' k) ⟨hx.1.2, hx.2⟩
  have hik := map_mem_imageOpens (hW i (h i hx.1.1)) (V := W' i ⊓ W' k) ⟨hx.1.1, hx.2⟩
  have hij := map_mem_imageOpens (hW i (h i hx.1.1)) (V := W' i ⊓ W' j) hx.1
  simpa only [restrictCochains₁_apply, BergmanSpace.representative_restrict _ _ hjk,
    BergmanSpace.representative_restrict _ _ hik, BergmanSpace.representative_restrict _ _ hij]
    using hξ i j k x ⟨⟨h i hx.1.1, h j hx.1.2⟩, h k hx.2⟩

/-- Restriction between the closed spaces of square-integrable cocycles. -/
def restrictCocycles₁ (h : ∀ i, W' i ≤ W i) :
    cocycles₁ g hW →L[ℂ] cocycles₁ g (subset_source_of_le hW h) :=
  ((restrictCochains₁ h).comp (cocycles₁ g hW).subtypeL).codRestrict _ fun ξ ↦
    restrictCochains₁_mem_cocycles₁ g hW h ξ.property

@[simp]
theorem coe_restrictCocycles₁ (h : ∀ i, W' i ≤ W i) (ξ : cocycles₁ g hW) :
    (restrictCocycles₁ g hW h ξ :
        (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W' i ⊓ W' j))) =
      restrictCochains₁ h ξ.val := (rfl)

section Compact

variable [Finite ι]

omit g in
include hW in
/-- If each `closure (W' i)` is compact and lies in `W i`, restriction of one-cochains is a compact
operator. -/
theorem isCompactOperator_restrictCochains₁ (hK : ∀ i, IsCompact (closure (W' i : Set X)))
    (hKW : ∀ i, closure (W' i : Set X) ⊆ W i) :
    IsCompactOperator (restrictCochains₁ (e := e) fun i ↦ subset_closure.trans (hKW i)) := by
  have hKij (i j : ι) : IsCompact (closure ((W' i ⊓ W' j : Opens X) : Set X)) :=
    (hK i).of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hKWij (i j : ι) : closure ((W' i ⊓ W' j : Opens X) : Set X) ⊆ (W i ⊓ W j : Opens X) :=
    fun x hx ↦ ⟨hKW i (closure_mono inter_subset_left hx),
      hKW j (closure_mono inter_subset_right hx)⟩
  have hKe (i j : ι) : closure ((W' i ⊓ W' j : Opens X) : Set X) ⊆ (e i).source :=
    (hKWij i j).trans (inf_subset_source hW i j)
  exact BergmanSpace.isCompactOperator_restrictPi₂ (F := ℂ)
    (fun i j ↦ isCompact_closure_imageOpens (hKij i j) (hKe i j))
    fun i j ↦ closure_imageOpens_subset (hKij i j) (hKe i j) (hKWij i j)

/-- If each `closure (W' i)` is compact and lies in `W i`, restriction of square-integrable
cocycles is a compact operator. -/
theorem isCompactOperator_restrictCocycles₁ (hK : ∀ i, IsCompact (closure (W' i : Set X)))
    (hKW : ∀ i, closure (W' i : Set X) ⊆ W i) :
    IsCompactOperator (restrictCocycles₁ g hW fun i ↦ subset_closure.trans (hKW i)) :=
  ((isCompactOperator_restrictCochains₁ hW hK hKW).comp_clm
      (cocycles₁ g hW).subtypeL).codRestrict
    (fun ξ ↦ restrictCochains₁_mem_cocycles₁ g hW _ ξ.property) (isClosed_cocycles₁ g _)

end Compact

/-! ### Compatible triples -/

variable (h' : ∀ i, W' i ≤ W i) (h'' : ∀ i, W'' i ≤ W' i)

/-- The defect of `ξ' = ξ + δη` at a point of an overlap `W'' i ⊓ W'' j`, in the frame of `i`, as
a continuous linear functional of the triple of cochains `(ξ, ξ', η)`; the component `ηⱼ`, read in
the frame of `j`, is converted by the factor `g i j x`. -/
private def tripleEval (i j : ι) {x : X} (hx : x ∈ W'' i ⊓ W'' j) :
    (((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) ×
      ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W' i ⊓ W' j))) ×
        ((i : ι) → bergmanSpace ℂ ((e i).imageOpens (W'' i)))) →L[ℂ] ℂ :=
  (WeightedBergmanSpace.evalCLM (map_mem_imageOpens (hW i (h' i (h'' i hx.1)))
      (V := W' i ⊓ W' j) ⟨h'' i hx.1, h'' j hx.2⟩)).comp ((proj₁ i j).comp
        ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))) -
    (WeightedBergmanSpace.evalCLM (map_mem_imageOpens (hW i (h' i (h'' i hx.1)))
      (V := W i ⊓ W j) ⟨h' i (h'' i hx.1), h' j (h'' j hx.2)⟩)).comp
        ((proj₁ i j).comp (ContinuousLinearMap.fst ℂ _ _)) -
    g i j x •
      (WeightedBergmanSpace.evalCLM (map_mem_imageOpens (hW j (h' j (h'' j hx.2))) hx.2)).comp
      ((ContinuousLinearMap.proj j).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))) +
    (WeightedBergmanSpace.evalCLM (map_mem_imageOpens (hW i (h' i (h'' i hx.1))) hx.1)).comp
      ((ContinuousLinearMap.proj i).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))

/-- The compatible triples `(ξ, ξ', η)` for overlap scalars `g`: square-integrable cocycles `ξ` on
`W` and `ξ'` on `W'`, and a square-integrable zero-cochain `η` on `W''`, with `ξ' = ξ + δη` on
`W''`. Here `ηⱼ` is converted into the frame of `i` by `g i j`, so `(δη)ᵢⱼ` is
`g i j * ηⱼ - ηᵢ` in chart coordinates. -/
def compatibleTriples :
    Submodule ℂ (((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) ×
      ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W' i ⊓ W' j))) ×
        ((i : ι) → bergmanSpace ℂ ((e i).imageOpens (W'' i)))) :=
  (cocycles₁ g hW).prod ((cocycles₁ g (subset_source_of_le hW h')).prod ⊤) ⊓
    ⨅ (i) (j) (x) (hx : x ∈ W'' i ⊓ W'' j),
      LinearMap.ker (tripleEval g hW h' h'' i j hx : _ →ₗ[ℂ] ℂ)

/-- A triple is compatible when `ξ` and `ξ'` are cocycles and the chart-read representatives
satisfy `ξ'ᵢⱼ (eᵢ x) = ξᵢⱼ (eᵢ x) + gᵢⱼ x * ηⱼ (eⱼ x) - ηᵢ (eᵢ x)`, in the frame of `i`, at every
point `x` of every overlap of `W''`. -/
theorem mem_compatibleTriples_iff
    {t : ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) ×
      ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W' i ⊓ W' j))) ×
        ((i : ι) → bergmanSpace ℂ ((e i).imageOpens (W'' i)))} :
    t ∈ compatibleTriples g hW h' h'' ↔ t.1 ∈ cocycles₁ g hW ∧
      t.2.1 ∈ cocycles₁ g (subset_source_of_le hW h') ∧ ∀ i j, ∀ x ∈ W'' i ⊓ W'' j,
        WeightedBergmanSpace.representative (t.2.1 i j) (e i x) =
          WeightedBergmanSpace.representative (t.1 i j) (e i x) +
            (g i j x * WeightedBergmanSpace.representative (t.2.2 j) (e j x) -
              WeightedBergmanSpace.representative (t.2.2 i) (e i x)) := by
  simp only [compatibleTriples, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_top,
    and_true, Submodule.mem_iInf, LinearMap.mem_ker, and_assoc]
  refine and_congr_right' (and_congr_right' (forall₄_congr fun i j x hx ↦ ?_))
  simp only [tripleEval, ContinuousLinearMap.coe_coe, add_apply, sub_apply,
    smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, WeightedBergmanSpace.evalCLM_apply, proj₁_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
  constructor <;> intro h <;> linear_combination h

/-- The compatible triples form a closed subspace, cut out by continuous point evaluations. -/
theorem isClosed_compatibleTriples :
    IsClosed (compatibleTriples g hW h' h'' :
      Set (((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) ×
        ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W' i ⊓ W' j))) ×
          ((i : ι) → bergmanSpace ℂ ((e i).imageOpens (W'' i))))) := by
  simp only [compatibleTriples, Submodule.coe_inf, Submodule.coe_iInf]
  refine IsClosed.inter ((isClosed_cocycles₁ g hW).prod ((isClosed_cocycles₁ g _).prod
    isClosed_univ)) ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun hx ↦ (tripleEval g hW h' h'' i j hx).isClosed_ker

instance completeSpace_compatibleTriples : CompleteSpace (compatibleTriples g hW h' h'') :=
  (isClosed_compatibleTriples g hW h' h'').completeSpace_coe

/-- The continuous linear projection of a compatible triple to its middle cocycle. -/
def middleProjection :
    compatibleTriples g hW h' h'' →L[ℂ] cocycles₁ g (subset_source_of_le hW h') :=
  (((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)).comp
    (compatibleTriples g hW h' h'').subtypeL).codRestrict _ fun t ↦
      ((mem_compatibleTriples_iff g hW h' h'').mp t.property).2.1

/-- The projection retains the middle cochain of the original compatible triple. -/
@[simp]
theorem coe_middleProjection (t : compatibleTriples g hW h' h'') :
    (middleProjection g hW h' h'' t).val = t.val.2.1 := by
  unfold middleProjection
  exact ContinuousLinearMap.coe_codRestrict_apply _ _ _ t

/-- The continuous linear projection of a compatible triple to its outer cocycle. -/
def outerProjection : compatibleTriples g hW h' h'' →L[ℂ] cocycles₁ g hW :=
  ((ContinuousLinearMap.fst ℂ _ _).comp (compatibleTriples g hW h' h'').subtypeL).codRestrict _
    fun t ↦ ((mem_compatibleTriples_iff g hW h' h'').mp t.property).1

/-- The projection retains the outer cochain of the original compatible triple. -/
@[simp]
theorem coe_outerProjection (t : compatibleTriples g hW h' h'') :
    (outerProjection g hW h' h'' t).val = t.val.1 := by
  unfold outerProjection
  exact ContinuousLinearMap.coe_codRestrict_apply _ _ _ t

end ChartBergman

/-! ### Compact holomorphic representatives -/

namespace ChartBergman

open MeasureTheory
open scoped ENNReal _root_.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M]
  {ι : Type*} {e : ι → OpenPartialHomeomorph M ℂ}
  {W : ι → Opens M} {U : ι → Set M}

/-- A holomorphic function on a larger chart domain gives a Bergman class on a relatively
compact smaller open, with exactly the original values. -/
theorem exists_representative_eq {e : OpenPartialHomeomorph M ℂ} {V : Opens M} {S : Set M}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hK : IsCompact (closure (V : Set M))) (hKS : closure (V : Set M) ⊆ S)
    (hKe : closure (V : Set M) ⊆ e.source) {f : M → ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f S) :
    ∃ u : bergmanSpace ℂ (e.imageOpens V),
      ∀ x ∈ V, WeightedBergmanSpace.representative u (e x) = f x := by
  have hfe : DifferentiableOn ℂ (f ∘ e.symm) (e.imageOpens V) :=
    ((hf.mono (subset_closure.trans hKS)).comp
      (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mono
        e.imageOpens_subset_target) fun z hz ↦ (e.mem_imageOpens.mp hz).2).differentiableOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKS)
  have hKC := e.isCompact_closure_imageOpens hK hKe
  let : IsFiniteMeasure (volume.restrict (e.imageOpens V : Set ℂ)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hKC.measure_lt_top).ne
  let B := BoundedHolomorphicFunctions.of (e.imageOpens V) (f ∘ e.symm) hfe C
    fun z hz ↦ hC _ (subset_closure (e.mem_imageOpens.mp hz).2)
  refine ⟨BergmanSpace.ofBounded B, fun x hx ↦ ?_⟩
  have hxe := hKe (subset_closure hx)
  have hex := e.map_mem_imageOpens hxe hx
  rw [BergmanSpace.representative_ofBounded _ hex,
    BoundedHolomorphicFunctions.extend_apply _ ⟨e x, hex⟩,
    BoundedHolomorphicFunctions.of_apply, Function.comp_apply, e.left_inv hxe]

/-- A native Bergman representative pulled back by its own holomorphic chart is holomorphic. -/
theorem mdifferentiableOn_representative_comp_chart
    {e : OpenPartialHomeomorph M ℂ} {A : Opens M}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M) (hA : (A : Set M) ⊆ e.source)
    (u : bergmanSpace ℂ (e.imageOpens A)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (WeightedBergmanSpace.representative u ∘ e) A := by
  exact (WeightedBergmanSpace.differentiableOn_representative u).mdifferentiableOn.comp
    (((contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn one_ne_zero).mono hA)
    fun x hx ↦ e.map_mem_imageOpens (hA hx) hx

/-- Restricting a holomorphic cocycle to relatively compact chart opens gives an actual
native Bergman cocycle with the same pointwise readings. -/
theorem exists_cocycle_representative_eq
    (g : ι → ι → M → ℂ)
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 M)
    (hKW : ∀ i, IsCompact (closure (W i : Set M)))
    (hWU : ∀ i, closure (W i : Set M) ⊆ U i)
    (hKeW : ∀ i, closure (W i : Set M) ⊆ (e i).source)
    (ζ : ι → ι → M → ℂ)
    (hζ : ∀ i j, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ζ i j) (U i ∩ U j))
    (hζc : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k,
      ζ i j x + g i j x • ζ j k x = ζ i k x) :
    ∃ Z : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j)),
      Z ∈ cocycles₁ g (fun i ↦ subset_closure.trans (hKeW i)) ∧ ∀ i j, ∀ x ∈ W i ⊓ W j,
        WeightedBergmanSpace.representative (Z i j) (e i x) = ζ i j x := by
  have hKij (i j : ι) : IsCompact (closure ((W i ⊓ W j : Opens M) : Set M)) :=
    (hKW i).of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  have hKUij (i j : ι) : closure ((W i ⊓ W j : Opens M) : Set M) ⊆ U i ∩ U j :=
    fun x hx ↦ ⟨hWU i (closure_mono inter_subset_left hx),
      hWU j (closure_mono inter_subset_right hx)⟩
  choose Z hZ using fun i j ↦ exists_representative_eq (he i) (hKij i j) (hKUij i j)
    ((closure_mono inter_subset_left).trans (hKeW i)) (hζ i j)
  refine ⟨Z, ?_, hZ⟩
  rw [mem_cocycles₁_iff]
  intro i j k x hx
  rw [hZ j k x ⟨hx.1.2, hx.2⟩, hZ i k x ⟨hx.1.1, hx.2⟩, hZ i j x hx.1]
  have hh := hζc i j k x
    ⟨⟨hWU i (subset_closure hx.1.1), hWU j (subset_closure hx.1.2)⟩,
      hWU k (subset_closure hx.2)⟩
  simp only [smul_eq_mul] at hh
  linear_combination hh

end ChartBergman

/-! ### Native sections from chart-read Bergman classes -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {e : OpenPartialHomeomorph X ℂ} {V V' : Opens X}

/-- A Bergman class on the plane open read from `V ⊆ e.source`, as the native holomorphic section
`x ↦ u (e x)` of the structure sheaf over `V`. -/
def chartSection (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hV : (V : Set X) ⊆ e.source) :
    bergmanSpace ℂ (e.imageOpens V) →ₗ[ℂ]
      (holomorphicStructureSheafModules 𝓘(ℂ) X).obj.obj (op V) where
  toFun u := holomorphicStructureSheafModules.ofContMDiff
    (fun x : V ↦ WeightedBergmanSpace.representative u (e x))
    (Manifold.mdifferentiable_restrict_comp_chart he hV fun x hx ↦
      ((WeightedBergmanSpace.differentiableOn_representative u).differentiableAt
        ((e.imageOpens V).isOpen.mem_nhds
          (map_mem_imageOpens (hV hx) hx))).mdifferentiableAt).contMDiff
  map_add' u v := by
    ext x
    simp [WeightedBergmanSpace.representative_add _ _
      (map_mem_imageOpens (hV x.property) x.property)]
  map_smul' c u := by
    ext x
    simp [WeightedBergmanSpace.representative_smul _ _
      (map_mem_imageOpens (hV x.property) x.property)]

@[simp]
theorem chartSection_apply (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hV : (V : Set X) ⊆ e.source) (u : bergmanSpace ℂ (e.imageOpens V)) (x : V) :
    chartSection he hV u x = WeightedBergmanSpace.representative u (e x) :=
  holomorphicStructureSheafModules.ofContMDiff_apply _ _ x

namespace ChartBergman

variable {ι : Type*} {e : ι → OpenPartialHomeomorph X ℂ} {W W' W'' : ι → Opens X}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) (hW : ∀ i, (W i : Set X) ⊆ (e i).source)

end ChartBergman

end TauCeti.RiemannSurface


namespace Bundle.Trivialization

open CategoryTheory Opposite Set TopologicalSpace
open TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ω F V 𝓘(ℂ)]
  (τ : Trivialization F (π F V)) [τ.IsLinear ℂ] (q : F ≃L[ℂ] ℂ)
  (hτa : τ.toOpenPartialHomeomorph ∈
    (contMDiffFiberwiseLinear X F 𝓘(ℂ) ω).maximalAtlas (TotalSpace F V))
  {e : OpenPartialHomeomorph X ℂ} {U U' : Opens X}

/-- A scalar Bergman class, read in an actual holomorphic line-bundle frame, gives a native
holomorphic section. No boundedness of the frame or compact containment is required. -/
def bergmanSection (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hU : (U : Set X) ⊆ e.source) (hτ : (U : Set X) ⊆ τ.baseSet) :
    bergmanSpace ℂ (e.imageOpens U) →ₗ[ℂ]
      (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op U) :=
  (τ.holomorphicSectionLinearEquiv q hτa hτ).symm.toLinearMap.comp
    (RiemannSurface.chartSection he hU)

/-- Evaluation of the native section in the chosen frame. -/
@[simp]
theorem bergmanSection_apply (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hU : (U : Set X) ⊆ e.source) (hτ : (U : Set X) ⊆ τ.baseSet)
    (u : bergmanSpace ℂ (e.imageOpens U)) (x : U) :
    τ.bergmanSection q hτa he hU hτ u x =
      τ.symmL ℂ x (q.symm (WeightedBergmanSpace.representative u (e x))) := by
  rw [bergmanSection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    τ.holomorphicSectionLinearEquiv_symm_apply q hτa hτ
      (RiemannSurface.chartSection he hU u) x, RiemannSurface.chartSection_apply he hU u x]

/-- The chosen scalar coordinate of a realized section is its original Bergman representative. -/
theorem bergmanSection_coordinate_self (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (hU : (U : Set X) ⊆ e.source) (hτ : (U : Set X) ⊆ τ.baseSet)
    (u : bergmanSpace ℂ (e.imageOpens U)) (x : U) :
    q (τ.continuousLinearMapAt ℂ x (τ.bergmanSection q hτa he hU hτ u x)) =
      WeightedBergmanSpace.representative u (e x) := by
  rw [bergmanSection_apply, τ.continuousLinearMapAt_symmL (hτ x.property), q.apply_symm_apply]

end Bundle.Trivialization


namespace OpenPartialHomeomorph

open CategoryTheory MeasureTheory Opposite Set TopologicalSpace
open TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
  {U W : Opens X} (hU : (U : Set X) ⊆ e.source)
  (hK : IsCompact (closure (W : Set X))) (hKU : closure (W : Set X) ⊆ U)

end OpenPartialHomeomorph

namespace Bundle.Trivialization

open CategoryTheory Opposite Set TopologicalSpace TauCeti

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ω F V 𝓘(ℂ)]
  (τ : Trivialization F (π F V)) [τ.IsLinear ℂ] (q : F ≃L[ℂ] ℂ)
  (hτa : τ.toOpenPartialHomeomorph ∈
    (contMDiffFiberwiseLinear X F 𝓘(ℂ) ω).maximalAtlas (TotalSpace F V))
  {e : OpenPartialHomeomorph X ℂ} {U W : Opens X}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
  (hU : (U : Set X) ⊆ e.source) (hτ : (U : Set X) ⊆ τ.baseSet)

/-- Reading a realized section in another actual frame multiplies by the native transition
scalar, with source frame first and target frame second. -/
theorem bergmanSection_coordinate (τ' : Trivialization F (π F V)) [τ'.IsLinear ℂ]
    (q' : F ≃L[ℂ] ℂ) (u : bergmanSpace ℂ (e.imageOpens U)) (x : U)
    (hx' : (x : X) ∈ τ'.baseSet) :
    q' (τ'.continuousLinearMapAt ℂ x (τ.bergmanSection q hτa he hU hτ u x)) =
      τ.scalarCoordChange τ' q q' x * WeightedBergmanSpace.representative u (e x) := by
  rw [← τ.scalarCoordChange_mul_coordinate τ' q q' (hτ x.property) hx',
    bergmanSection_apply, τ.continuousLinearMapAt_symmL (hτ x.property), q.apply_symm_apply]

end Bundle.Trivialization

namespace TauCeti.RiemannSurface.ChartBergman

open Bundle

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ω F V 𝓘(ℂ)]
  {ι : Type*} (τ : ι → Trivialization F (π F V)) [∀ i, Bundle.Trivialization.IsLinear ℂ (τ i)]
  (q : ι → F ≃L[ℂ] ℂ)
  (hτa : ∀ i, (τ i).toOpenPartialHomeomorph ∈
    (contMDiffFiberwiseLinear X F 𝓘(ℂ) ω).maximalAtlas (TotalSpace F V))
  {e : ι → OpenPartialHomeomorph X ℂ} (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
  {W W' W'' : ι → Opens X} (hW : ∀ i, (W i : Set X) ⊆ (e i).source)
  (hτ : ∀ i, (W i : Set X) ⊆ (τ i).baseSet)

/-- Realize a one-cochain in the frame of its first index, with no bounded frame-change
hypothesis. -/
def toBundleSections₁ :
    ((i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) →ₗ[ℂ]
      ((i j : ι) → (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj (op (W i ⊓ W j))) :=
  LinearMap.piMap fun i ↦ LinearMap.piMap fun j ↦
    (τ i).bergmanSection (q i) (hτa i) (he i) (inf_subset_source hW i j)
      (fun _ hx ↦ hτ i hx.1)

/-- Each overlap component is realized in the actual frame of its first index. -/
@[simp]
theorem toBundleSections₁_apply
    (ξ : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))) (i j : ι) :
    toBundleSections₁ τ q hτa he hW hτ ξ i j =
      (τ i).bergmanSection (q i) (hτa i) (he i) (inf_subset_source hW i j)
        (fun _ hx ↦ hτ i hx.1) (ξ i j) := by rfl

/-- The native cocycle identity has exactly the scalar transition factors computed from the
actual holomorphic frames. The scalar for `(i,j)` converts frame `j` into frame `i`. -/
theorem mem_cocycles₁_iff_toBundleSections₁_apply
    {ξ : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))} :
    ξ ∈ cocycles₁ (fun i j ↦ (τ j).scalarCoordChange (τ i) (q j) (q i)) hW ↔
      ∀ i j k, ∀ x (hx : x ∈ W i ⊓ W j ⊓ W k),
        toBundleSections₁ τ q hτa he hW hτ ξ j k ⟨x, hx.1.2, hx.2⟩ -
            toBundleSections₁ τ q hτa he hW hτ ξ i k ⟨x, hx.1.1, hx.2⟩ +
          toBundleSections₁ τ q hτa he hW hτ ξ i j ⟨x, hx.1⟩ = 0 := by
  rw [mem_cocycles₁_iff]
  refine forall₄_congr fun i j k x ↦ forall_congr' fun hx ↦ ?_
  let L := ((τ i).continuousLinearEquivAt ℂ x (hτ i hx.1.1)).trans (q i)
  rw [← L.map_eq_zero_iff]
  simp only [map_add, map_sub, L, ContinuousLinearEquiv.trans_apply,
    Trivialization.coe_continuousLinearEquivAt_eq, toBundleSections₁_apply]
  rw [(τ j).bergmanSection_coordinate (q j) (hτa j) (he j)
    (inf_subset_source hW j k) (fun _ hy ↦ hτ j hy.1) (τ i) (q i)
    (ξ j k) ⟨x, hx.1.2, hx.2⟩ (hτ i hx.1.1)]
  rw [(τ i).bergmanSection_coordinate_self (q i) (hτa i) (he i)
      (inf_subset_source hW i k) (fun _ hy ↦ hτ i hy.1) (ξ i k) ⟨x, hx.1.1, hx.2⟩,
    (τ i).bergmanSection_coordinate_self (q i) (hτa i) (he i)
      (inf_subset_source hW i j) (fun _ hy ↦ hτ i hy.1) (ξ i j) ⟨x, hx.1⟩]

/-- Twisted scalar cocycles are precisely native section cocycles, with the three actual
presheaf restrictions to the triple overlap and the usual alternating signs. -/
theorem mem_cocycles₁_iff_toBundleSections₁
    {ξ : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))} :
    ξ ∈ cocycles₁ (fun i j ↦ (τ j).scalarCoordChange (τ i) (q j) (q i)) hW ↔
      ∀ i j k,
        (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.map
            (homOfLE (show W i ⊓ W j ⊓ W k ≤ W j ⊓ W k from
              fun _ hx ↦ ⟨hx.1.2, hx.2⟩)).op (toBundleSections₁ τ q hτa he hW hτ ξ j k) -
          (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.map
            (homOfLE (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W k from
              fun _ hx ↦ ⟨hx.1.1, hx.2⟩)).op (toBundleSections₁ τ q hτa he hW hτ ξ i k) +
          (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.map
            (homOfLE inf_le_left).op (toBundleSections₁ τ q hτa he hW hτ ξ i j) = 0 := by
  rw [mem_cocycles₁_iff_toBundleSections₁_apply τ q hτa he hW hτ]
  refine forall₃_congr fun i j k ↦ ?_
  rw [holomorphicSectionSheaf.ext_iff, Subtype.forall]
  simp only [holomorphicSectionSheaf.add_apply, holomorphicSectionSheaf.sub_apply,
    holomorphicSectionSheaf.map_apply, holomorphicSectionSheaf.zero_apply]

/-- Realized in the actual frames of a line bundle, a square-integrable one-cochain is a native
Čech cocycle of the sheaf of holomorphic sections exactly when it is a cocycle for the frame
transition scalars. -/
theorem toBundleSections₁_mem_cocycles₁_iff
    {ξ : (i j : ι) → bergmanSpace ℂ ((e i).imageOpens (W i ⊓ W j))} :
    toBundleSections₁ τ q hτa he hW hτ ξ ∈
        Topology.CechOne.cocycles₁ (holomorphicSectionSheaf 𝓘(ℂ) F V).obj W ↔
      ξ ∈ cocycles₁ (fun i j ↦ (τ j).scalarCoordChange (τ i) (q j) (q i)) hW :=
  (Topology.CechOne.mem_cocycles₁_iff _ _).trans
    (mem_cocycles₁_iff_toBundleSections₁ τ q hτa he hW hτ).symm

end TauCeti.RiemannSurface.ChartBergman
