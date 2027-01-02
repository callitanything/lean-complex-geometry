module

public import ComplexGeometry.Manifold.Canonical.Descent.CoverCoordinate
import ComplexGeometry.Manifold.Canonical.Descent.RootCharacter
public import Mathlib.Topology.Covering.Quotient
public import ComplexGeometry.Manifold.Canonical.Ring.Order

/-!
# The canonical order from local volume coordinates on a covering

If the coordinate changes over deck transformations have constant
Jacobians given by a finite character, the order of the character
is the exact canonical order of the compact target.
-/

public section

open Function Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {p : X → Y} {v : X → ℂ} {x : X} {e : X ≃ E} {q : Y}

namespace IsCoverCoordinate

theorem continuousAt_volume (h : IsCoverCoordinate p e x) (hp : Continuous p)
    (hq : p x ∈ (chartAt E q).source)
    (hv : ∀ᶠ z in 𝓝 x, v z = (coverJacobian p e z)⁻¹) :
    ContinuousAt (fun z ↦ transition E (p z) q (p z) * v z) x := by
  have hc := (h.inv_jacobian_regular hq).continuousAt.comp h.continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.eventually, hv, ((chartAt E q).open_source.preimage hp).mem_nhds
    (show x ∈ p ⁻¹' (chartAt E q).source from hq)] with z hz he hy
  rw [he]
  exact hz.transition_mul_inv hy _

theorem contMDiffAt_powerCoeff (h : IsCoverCoordinate p e x)
    (hq : p x ∈ (chartAt E q).source) {s : Y → ℂ} {n : ℕ}
    (hs : ∀ᶠ z in 𝓝 x, s (p z) = ((coverJacobian p e z)⁻¹) ^ n) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E n s q) (p x) := by
  let φ := p ∘ e.symm
  have hf : φ (e x) = p x := by simp [φ]
  have hm : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (powerCoeff E n s q ∘ φ) (e x) := by
    apply ((h.inv_jacobian_regular hq).pow n).congr_of_eventuallyEq
    have hy : φ (e x) ∈ (chartAt E q).source := hf ▸ hq
    have hs' : ∀ᶠ z in 𝓝 (e.symm (e x)), s (p z) = ((coverJacobian p e z)⁻¹) ^ n :=
      by rw [e.symm_apply_apply]; exact hs
    have he' : ∀ᶠ z in 𝓝 (e.symm (e x)), IsCoverCoordinate p e z :=
      by rw [e.symm_apply_apply]; exact h.eventually
    filter_upwards [h.continuousAt_symm hs', h.continuousAt_symm he',
      h.chart.contMDiffAt.continuousAt.preimage_mem_nhds ((chartAt E q).open_source.mem_nhds hy)]
      with w hw he hy'
    have ht := (show IsCoverCoordinate p e (e.symm w) from he).transition_mul_inv
      (q := q) hy' (e x)
    rw [e.apply_symm_apply] at ht
    change transition E (p (e.symm w)) q (p (e.symm w)) ^ (n : ℤ) * s (p (e.symm w)) = _
    change s (p (e.symm w)) = _ at hw
    rw [hw, zpow_natCast, ← mul_pow, ht]
  have hc := hm.comp_of_eq h.chart.contMDiffAt_localInverse
    (h.chart.localInverse_left_inv h.chart.localInverse_mem_target)
  rw [← hf]
  apply hc.congr_of_eventuallyEq
  filter_upwards [h.chart.localInverse_open_source.mem_nhds h.chart.localInverse_mem_source]
    with y hy
  exact (congrArg (powerCoeff E n s q) (h.chart.localInverse_right_inv hy)).symm

end IsCoverCoordinate

theorem canonicalOrder_eq_of_cover_coordinates {G ι : Type*} [Group G] [MulAction G X]
    [ConnectedSpace X] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (hp : IsQuotientCoveringMap p G) (χ : G →* ℂˣ) [Finite χ.range]
    (r : ι → (X ≃ E)) (hr : ∀ x, ∃ i, IsCoverCoordinate p (r i) x)
    (hj : ∀ (g : G) (i j : ι) (z : E),
      DifferentiableAt ℂ (r j ∘ (fun x : X ↦ g • x) ∘ (r i).symm) z →
      jacobian (r j ∘ (fun x : X ↦ g • x) ∘ (r i).symm) z = (χ g : ℂ)) :
    canonicalOrder E Y = orderOf χ := by
  classical
  have := hp.toContinuousConstSMul
  choose i hi using hr
  let v := fun x ↦ (coverJacobian p (r (i x)) x)⁻¹
  have hv (x : X) : v x ≠ 0 := inv_ne_zero (hi x).ne_zero
  have hscale (g : G) (x : X) (k : ι) (hk : IsCoverCoordinate p (r k) x) :
      v (g • x) = (χ g : ℂ) * (coverJacobian p (r k) x)⁻¹ := by
    obtain ⟨hd, he⟩ := hk.compare (continuous_const_smul g).continuousAt
      (fun _ ↦ hp.map_smul g) (hi (g • x))
    rw [hj g k _ _ hd] at he
    rw [he, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (χ g).ne_zero, one_mul]
  have hvloc (x : X) : ∀ᶠ z in 𝓝 x, v z = (coverJacobian p (r (i x)) z)⁻¹ :=
    (hi x).eventually.mono (fun z hz ↦ by simpa using hscale 1 z (i x) hz)
  have hchar (g : G) (x : X) : v (g • x) = (χ g : ℂ) * v x := hscale g x _ (hi x)
  obtain ⟨a, ha⟩ := hp.surjective.hasRightInverse
  let s := fun y ↦ v (a y) ^ orderOf χ
  have hs (x : X) : s (p x) = v x ^ orderOf χ := by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp (ha (p x)))
    have hone : (χ g : ℂ) ^ orderOf χ = 1 := by
      simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val,
        Units.val_one] using congrArg (fun c : G →* ℂˣ ↦ (c g : ℂ)) (pow_orderOf_eq_one χ)
    unfold s
    rw [← hg, hchar, mul_pow, hone, one_mul]
  refine canonicalOrder_eq_of_root_character hp.continuous hp.surjective (fun g _ ↦ hp.map_smul g)
    χ hv hchar (fun x _ hq ↦ (hi x).continuousAt_volume hp.continuous hq (hvloc x)) ?_ hs
  intro q y hy
  obtain ⟨x, rfl⟩ := hp.surjective y
  apply ContMDiffAt.contMDiffWithinAt
  apply (hi x).contMDiffAt_powerCoeff hy
  filter_upwards [hvloc x] with z hz
  rw [hs, hz]

end ComplexGeometry
