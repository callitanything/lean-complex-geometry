module

public import ComplexGeometry.Surface.ProjectivePlane.AffineVanishing
public import ComplexGeometry.Manifold.Canonical.Coordinates.Parametrizations
public import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Surface.ProjectivePlane.Atlas

/-!
# Positive pluricanonical powers on a surface isomorphic to the plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [CompactSpace X] [T2Space X] in
theorem canonicalPower_eq_bot_of_plane
    (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) (d : finrank ℂ E = 2)
    {m : ℕ} (hm : 0 < m) : canonicalPower E X (m : ℤ) = ⊥ := by
  let j := (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])).toContinuousLinearEquiv
  let p (i : Fin 3) := e.symm ∘ (affine i).symm ∘ j
  have hp (i : Fin 3) : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (p i) := fun x ↦
    (j.toDiffeomorph.isLocalDiffeomorph x).comp _ _
      ((isLocalDiffeomorph_affine_symm i (j x)).comp _ _ (e.symm.isLocalDiffeomorph _))
  apply eq_bot_iff.mpr
  intro s hs
  let u (i : Fin 3) := powerPullback E (p i) (m : ℤ) s ∘ j.symm
  have hd (i : Fin 3) : Differentiable ℂ (u i) :=
    ((mem_canonicalPower_model_iff.mp (powerPullback_mem (hp i) hs)).differentiable
      (by simp)).comp j.symm.differentiable
  have he (w : ℂ × ℂ) (hw : w.1 ≠ 0) :
      jacobian pivotChange w ^ m * u 1 (pivotChange w) = u 0 w := by
    have hloc : p 1 ∘ j.symm ∘ pivotChange =ᶠ[𝓝 w] p 0 ∘ j.symm := by
      filter_upwards [continuous_fst.continuousAt.eventually_ne hw] with y hy
      simp only [p,comp_apply,j.apply_symm_apply,affine_symm_pivotChange hy]
    simpa only [zpow_natCast,u,comp_apply] using powerPullback_change_at j
      (contDiffAt_pivotChange hw) (hp 1).contMDiff.contMDiffAt hloc (m : ℤ) s
  change s = 0
  apply canonicalPower_eq_zero_of_eventuallyEq hs (x := p 0 0)
  filter_upwards [(hp 0).isOpenMap.isOpen_range.mem_nhds (mem_range_self (f := p 0) 0)] with y hy
  obtain ⟨x,rfl⟩ := hy
  have hh := zero_of_pivotChange hm (hd 0) (hd 1).continuous.continuousAt he (j x).1 (j x).2
  change powerPullback E (p 0) (m : ℤ) s (j.symm (j x)) = 0 at hh
  rw [j.symm_apply_apply,powerPullback] at hh
  exact (mul_eq_zero.mp hh).resolve_left (zpow_ne_zero _
    (mapJacobian_ne_zero (hp 0 x) (mem_chart_source E _) (mem_chart_source E _)))

theorem kodairaDimension_eq_bot_of_plane
    (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) (d : finrank ℂ E = 2) :
    kodairaDimension E X = ⊥ :=
  (kodairaDimension_eq_bot_iff E X).mpr fun m hm ↦
    (plurigenus_eq_zero_iff E X m).mpr (canonicalPower_eq_bot_of_plane e d hm)

end ComplexGeometry.ProjectivePlane
