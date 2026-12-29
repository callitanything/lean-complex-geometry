module

public import ComplexGeometry.LineBundle.Section.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Coefficients of powers of a line bundle on concentric balls
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module Metric

variable {E X α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X α)

/-- A family of local coordinates with a chosen frame on the whole doubled
closed ball. Injectivity of the parametrization is unnecessary. -/
structure FramedBall (d : ℕ) where
  index : α
  radius : ℝ
  pos : 0 < radius
  param : (Fin d → ℂ) → X
  regular : ∀ z ∈ closedBall 0 (2 * radius), ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ,E) ∞ param z
  mem : ∀ z ∈ closedBall 0 (2 * radius), param z ∈ L.domain index

namespace FramedBall

variable {L} {d : ℕ} (P : L.FramedBall d)

theorem maps_inner {z : Fin d → ℂ} (hz : z ∈ closedBall 0 P.radius) :
    P.param z ∈ L.domain P.index :=
  P.mem z (closedBall_subset_closedBall (by linarith [P.pos]) hz)

/-- Coefficients on the ball, linear in the section. -/
def localMap (m : ℕ) :
    (L.power m).sections →ₗ[ℂ] ((Fin d → ℂ) → ℂ) where
  toFun s z := (L.power m).coeff s.val P.index (P.param z)
  map_add' s t := by funext z; simp [coeff, mul_add]
  map_smul' c s := by funext z; simp [coeff, mul_left_comm]

theorem localMap_apply (m : ℕ) (s : (L.power m).sections) (z : Fin d → ℂ) :
    P.localMap m s z = L.factor (L.indexAt (P.param z)) P.index (P.param z) ^ m *
      s.val (P.param z) := by
  change (L.power m).coeff s.val P.index (P.param z) = _
  simp [coeff, power]

theorem analytic_localMap (m : ℕ) (s : (L.power m).sections) :
    AnalyticOnNhd ℂ (P.localMap m s) (closedBall 0 (2 * P.radius)) := by
  intro z hz
  have hx := P.mem z hz
  have hs := (s.property P.index _ hx).contMDiffAt
    ((L.domain P.index).isOpen.mem_nhds hx)
  have hd : ContDiffAt ℂ 1 (P.localMap m s) z :=
    (hs.comp z (P.regular z hz)).contDiffAt.of_le (by simp)
  obtain ⟨V, hV, hv⟩ := hd.contDiffOn le_rfl (by simp)
  exact (hv.differentiableOn (by simp)).analyticAt_of_finiteDimensional hV

theorem analyticAt_localMap (m : ℕ) (s : (L.power m).sections) :
    AnalyticAt ℂ (P.localMap m s) 0 :=
  P.analytic_localMap m s _ (mem_closedBall_self (mul_nonneg (by norm_num) P.pos.le))

end FramedBall

end ComplexGeometry.LineCocycle
