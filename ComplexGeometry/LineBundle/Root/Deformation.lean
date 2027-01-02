module

import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.LineBundle.Root.Lift
public import Mathlib.Topology.Homotopy.Lifting
public import ComplexGeometry.LineBundle.Root.Basic

/-!
# Roots from a deformation into a subset

The subset is given only its induced topology. Neither smoothness of that
subset nor a homotopy fixing it pointwise is needed for existence. The
result need not restrict to the specified choice on the subset.
-/

public section

open Set unitInterval
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
  {p : M → B} {S : Set B}

/-- Lift the deformation through the first cover and reverse it in the second. -/
theorem exists_section_over_cover_of_deformation {X : Type*} [TopologicalSpace X]
    {q : X → M} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (H : C(I × B, B)) (h₀ : ∀ b, H (0, b) = b) (h₁ : ∀ b, H (1, b) ∈ S)
    (v : (p ⁻¹' S) → X) (hv : Continuous v) (he : ∀ x, q (v x) = x.val) :
    ∃ u : M → X, Continuous u ∧ q ∘ u = id := by
  let K : C(I × M, B) := H.comp ((ContinuousMap.id I).prodMap ⟨p, hp.continuous⟩)
  have hk : ∀ x, K (0, x) = p ((ContinuousMap.id M) x) := fun x ↦ h₀ (p x)
  let F := hp.liftHomotopy K (ContinuousMap.id M) hk
  have hF (t : I) (x : M) : p (F (t, x)) = H (t, p x) :=
    congr_fun (hp.liftHomotopy_lifts K (ContinuousMap.id M) hk) (t, x)
  have hFS (x : M) : F (1, x) ∈ p ⁻¹' S := by
    change p (F (1, x)) ∈ S
    rw [hF]
    exact h₁ (p x)
  let r : M → p ⁻¹' S := fun x ↦ ⟨F (1, x), hFS x⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    exact F.continuous.comp (continuous_const.prodMk continuous_id)
  let v₀ : C(M, X) := ⟨v ∘ r, hv.comp hr⟩
  let J : C(I × M, M) := ⟨fun z ↦ F (unitInterval.symm z.1, z.2),
    F.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  have hj : ∀ x, J (0, x) = q (v₀ x) := by
    intro x
    change F (unitInterval.symm 0, x) = q (v (r x))
    simpa using (he (r x)).symm
  let G := hq.liftHomotopy J v₀ hj
  let u : C(M, X) := G.comp ((ContinuousMap.const M (1 : I)).prodMk (ContinuousMap.id M))
  refine ⟨u, u.continuous, ?_⟩
  funext x
  change q (G (1, x)) = x
  rw [show q (G (1, x)) = J (1, x) from
    congr_fun (hq.liftHomotopy_lifts J v₀ hj) (1, x)]
  change F (unitInterval.symm 1, x) = x
  rw [unitInterval.symm_one]
  exact hp.liftHomotopy_zero K (ContinuousMap.id M) hk x

namespace LineCocycle.Root

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {L : LineCocycle E M ι}
  {n : ℕ} {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

/-- A continuous root along the inverse image gives a holomorphic root on
the whole manifold. No compactness or connectedness is required. -/
theorem exists_frame_root_of_deformation (hp : IsCoveringMap p)
    (H : C(I × B, B)) (h₀ : ∀ b, H (0, b) = b) (h₁ : ∀ b, H (1, b) ∈ S)
    (v : (p ⁻¹' S) → L.Root s hn hs) (hv : Continuous v)
    (he : ∀ x, (v x).base = x.val) :
    ∃ t : L.sections, (∀ x, t.val x ≠ 0) ∧ ∀ x, t.val x ^ n = s.val x := by
  obtain ⟨u, hu, heu⟩ := exists_section_over_cover_of_deformation hp isCoveringMap_base H h₀ h₁ v hv he
  have hid : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (id : M → M) := contMDiff_id
  let t := liftEquiv (hn := hn) (hs := hs) hid ⟨u, hu, heu⟩
  have ht : (fun x ↦ (u x).value) ∈ L.sections := by
    have hh := t.val.property
    change (fun x ↦ (u x).value) ∈ (L.pullback hid).sections at hh
    simpa only [LineCocycle.pullback_id] using hh
  refine ⟨⟨fun x ↦ (u x).value, ht⟩, ?_, ?_⟩
  · intro x
    exact value_ne_zero (u x)
  · intro x
    have hh := (u x).equation
    have hb := congr_fun heu x
    change (u x).base = x at hb
    rw [hb] at hh
    exact hh

end LineCocycle.Root

end ComplexGeometry
