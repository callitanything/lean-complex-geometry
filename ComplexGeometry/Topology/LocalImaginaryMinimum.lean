module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Connected.Clopen

/-!
# Local functions differing by real constants on a compact space
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
  {U : ι → Opens X} {g : ∀ i, U i → ℂ}

/-- Local constancy at a local minimum of the imaginary part. -/
def ConstantAtImaginaryMin (f : X → ℂ) : Prop :=
  ∀ x, IsLocalMin (Complex.im ∘ f) x → ∀ᶠ y in 𝓝 x, f y = f x

/-- If the imaginary parts agree on overlaps, they have a common minimum
and every branch is locally constant. -/
theorem isLocallyConstant_of_im_eq [CompactSpace X] [PreconnectedSpace X]
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (hg : ∀ i, Continuous (g i)) (hm : ∀ i, ConstantAtImaginaryMin (g i))
    (he : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j),
      (g i ⟨x, hi⟩).im = (g j ⟨x, hj⟩).im) :
    ∀ i, IsLocallyConstant (g i) := by
  classical
  by_cases hX : Nonempty X
  · let : Nonempty X := hX
    let index (x : X) : ι := (hc x).choose
    have hi (x : X) : x ∈ U (index x) := (hc x).choose_spec
    let F (x : X) : ℝ := (g (index x) ⟨x, hi x⟩).im
    have hF (i : ι) (x : U i) : F x.val = (g i x).im := he (index x.val) i x.val (hi x.val) x.property
    have hcont : Continuous F := by
      apply continuous_of_cover_nhds (s := fun i ↦ (U i : Set X))
      · intro x
        obtain ⟨i, hx⟩ := hc x
        exact ⟨i, (U i).isOpen.mem_nhds hx⟩
      · intro i
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (fun x : U i ↦ F x.val) = fun x ↦ (g i x).im := funext (hF i)
        change Continuous (fun x : U i ↦ F x.val)
        rw [heq]
        exact Complex.continuous_im.comp (hg i)
    obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    let A : Set X := {x | F x = F x₀}
    have hclosed : IsClosed A := isClosed_eq hcont continuous_const
    have hopen : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      let i := index x
      let u : U i := ⟨x, hi x⟩
      have hu : IsLocalMin (Complex.im ∘ g i) u := by
        filter_upwards [] with y
        change (g i u).im ≤ (g i y).im
        rw [← hF i u, ← hF i y, hx]
        exact hmin (Set.mem_univ y.val)
      have hh := hm i u hu
      have hh' : ∀ᶠ y in 𝓝 u, F y.val = F x₀ := by
        filter_upwards [hh] with y hy
        rw [hF i y, hy, ← hF i u]
        exact hx
      have hemb := (U i).isOpen.isOpenEmbedding_subtypeVal
      rw [← hemb.map_nhds_eq u]
      exact hh'
    have hall : A = Set.univ := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, rfl⟩)
    intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    apply hm i u
    filter_upwards [] with v
    change (g i u).im ≤ (g i v).im
    rw [← hF i u, ← hF i v]
    have hu : F u.val = F x₀ := by have := (Set.mem_univ u.val); rw [← hall] at this; exact this
    have hv : F v.val = F x₀ := by have := (Set.mem_univ v.val); rw [← hall] at this; exact this
    rw [hu, hv]
  · let : IsEmpty X := not_nonempty_iff.mp hX
    intro i
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    exact isEmptyElim u.val

end ComplexGeometry
