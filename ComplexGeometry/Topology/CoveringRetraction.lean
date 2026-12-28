module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Restricting a connected cover to a fibre

The inverse image of a strong deformation retract is connected in a connected
cover. A product with a convex parameter space gives such a retraction to
any one fibre, without choosing a trivialization of the cover.
-/

public section

open Set unitInterval

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}

/-- Lift a deformation fixing the retract pointwise. -/
theorem exists_retraction_preimage_of_covering (hp : IsCoveringMap p)
    {s : Set Y} (H : C(I × Y, Y)) (h₀ : ∀ y, H (0, y) = y)
    (h₁ : ∀ y, H (1, y) ∈ s) (hfix : ∀ t, ∀ y ∈ s, H (t, y) = y) :
    ∃ r : C(X, X), (∀ x, r x ∈ p ⁻¹' s) ∧ ∀ x ∈ p ⁻¹' s, r x = x := by
  let K : C(I × X, Y) := H.comp ((ContinuousMap.id I).prodMap ⟨p, hp.continuous⟩)
  have hk : ∀ x, K (0, x) = p ((ContinuousMap.id X) x) := fun x => h₀ (p x)
  let L := hp.liftHomotopy K (ContinuousMap.id X) hk
  let r : C(X, X) := L.comp ((ContinuousMap.const X (1 : I)).prodMk (ContinuousMap.id X))
  refine ⟨r, ?_, ?_⟩
  · intro x
    change p (L (1, x)) ∈ s
    rw [show p (L (1, x)) = H (1, p x) from congr_fun (hp.liftHomotopy_lifts K (ContinuousMap.id X) hk) (1, x)]
    exact h₁ (p x)
  · intro x hx
    change L (1, x) = x
    calc
      L (1, x) = L (0, x) := by
        apply hp.const_of_comp (L.continuous.comp (continuous_id.prodMk continuous_const))
        intro t t'
        change p (L (t, x)) = p (L (t', x))
        rw [show p (L (t, x)) = H (t, p x) from congr_fun (hp.liftHomotopy_lifts K (ContinuousMap.id X) hk) (t, x),
            show p (L (t', x)) = H (t', p x) from congr_fun (hp.liftHomotopy_lifts K (ContinuousMap.id X) hk) (t', x)]
        exact (hfix t (p x) hx).trans (hfix t' (p x) hx).symm
      _ = x := hp.liftHomotopy_zero K (ContinuousMap.id X) hk x

/-- This conclusion needs no compactness, local connectedness or finiteness. -/
theorem isConnected_preimage_of_strongDeformationRetract [ConnectedSpace X]
    (hp : IsCoveringMap p) {s : Set Y} (H : C(I × Y, Y)) (h₀ : ∀ y, H (0, y) = y)
    (h₁ : ∀ y, H (1, y) ∈ s) (hfix : ∀ t, ∀ y ∈ s, H (t, y) = y) :
    IsConnected (p ⁻¹' s) := by
  obtain ⟨r, hr, hfixr⟩ := exists_retraction_preimage_of_covering hp H h₀ h₁ hfix
  have heq : Set.range r = p ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact hr y
    · intro hx
      exact ⟨x, hfixr x hx⟩
  rw [← heq]
  exact isConnected_range r.continuous

/-- The fibre over each parameter is connected after passing to a connected cover
of the total space. Only the product on the base of the cover is required. -/
theorem isConnected_fibre_of_covering_of_product [ConnectedSpace X]
    (hp : IsCoveringMap p) {F V : Type*} [TopologicalSpace F]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    {s : Set V} (hs : Convex ℝ s)
    {f : Y → s} (e : Y ≃ₜ F × s) (he : ∀ y, (e y).2 = f y) (c : s) :
    IsConnected ((f ∘ p) ⁻¹' {c}) := by
  let H : C(I × Y, Y) :=
    ⟨fun z => e.symm ((e z.2).1, ⟨(1 - (z.1 : ℝ)) • ((e z.2).2 : V) + (z.1 : ℝ) • (c : V),
      hs ((e z.2).2).property c.property (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 _)⟩), by
      apply e.symm.continuous.comp
      apply Continuous.prodMk
      · exact e.continuous.fst.comp continuous_snd
      · apply Continuous.subtype_mk
        fun_prop⟩
  have h₀ : ∀ y, H (0, y) = y := by
    intro y
    simp [H]
  have h₁ : ∀ y, H (1, y) ∈ f ⁻¹' {c} := by
    intro y
    change f (H (1, y)) = c
    rw [← he]
    simp [H]
  have hfix : ∀ t, ∀ y ∈ f ⁻¹' {c}, H (t, y) = y := by
    intro t y hy
    have hy' : (e y).2 = c := (he y).trans hy
    apply e.injective
    change e (e.symm ((e y).1, ⟨(1 - (t : ℝ)) • ((e y).2 : V) + (t : ℝ) • (c : V), _⟩)) = e y
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp only [hy']
      rw [← add_smul, sub_add_cancel, one_smul]
  simpa [Set.preimage_comp] using isConnected_preimage_of_strongDeformationRetract hp H h₀ h₁ hfix

end ComplexGeometry
