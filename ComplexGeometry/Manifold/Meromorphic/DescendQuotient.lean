module

import ComplexGeometry.Manifold.Meromorphic.LocalCross
public import ComplexGeometry.Manifold.Meromorphic.Basic
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# A descent criterion for quotients on a dense set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open holomorphicGerms MeromorphicFunction

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {X : Type*} [TopologicalSpace X] {p : X → Y} {s t : X → ℂ}

private theorem cross_of_dense (hp : Continuous p) (hs : Surjective p)
    (ht : Dense {x | t x ≠ 0}) {y : Y} {a b c d : Y → ℂ}
    (ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a y) (hb : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b y)
    (hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ c y) (hd : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ d y)
    (he : ∀ᶠ z in 𝓝 y, ∀ x, p x = z → a z * t x = b z * s x)
    (hf : ∀ᶠ z in 𝓝 y, ∀ x, p x = z → c z * t x = d z * s x) :
    a * d =ᶠ[𝓝 y] c * b := by
  have hD : Dense (p '' {x | t x ≠ 0}) := hs.denseRange.dense_image hp ht
  have h := ((he.and hf).and (eventually_contMDiffAt_scalar (ha.mul hd))).and
    (eventually_contMDiffAt_scalar (hc.mul hb))
  obtain ⟨U,hU,ho,hy⟩ := mem_nhds_iff.mp h
  have h₁ : ContinuousOn (a * d) U :=
    fun _ hz ↦ (hU hz).1.2.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (c * b) U :=
    fun _ hz ↦ (hU hz).2.continuousAt.continuousWithinAt
  have heq : EqOn (a * d) (c * b) (U ∩ p '' {x | t x ≠ 0}) := by
    rintro _ ⟨hz,x,hx,rfl⟩
    obtain ⟨h₃,h₄⟩ := (hU hz).1.1
    apply mul_right_cancel₀ (show t x ≠ 0 from hx)
    simp only [Pi.mul_apply]
    linear_combination d (p x) * h₃ x rfl - b (p x) * h₄ x rfl
  filter_upwards [ho.mem_nhds hy] with z hz
  exact
    heq.of_subset_closure h₁ h₂ inter_subset_left (hD.open_subset_closure_inter ho) hz

/-- Local quotients on the target can be matched against arbitrary functions
on the source. No continuity in the source frames is required. -/
theorem exists_of_dense_quotient (hp : Continuous p) (hs : Surjective p)
    (ht : Dense {x | t x ≠ 0})
    (h : ∀ y, ∃ (a b : Y → ℂ) (_ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a y)
      (hb : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b y), ofFun hb ≠ 0 ∧
      ∀ᶠ z in 𝓝 y, ∀ x, p x = z → a z * t x = b z * s x) :
    ∃ F : meromorphicFunctions E Y, ∀ y, ∃ a b : Y → ℂ, RepresentsAt E F.val a b y ∧
      ∀ᶠ z in 𝓝 y, ∀ x, p x = z → a z * t x = b z * s x := by
  choose a b ha hb hn he using h
  obtain ⟨F,hF⟩ := exists_of_local_cross ha hb hn (by
    intro y
    filter_upwards [eventually_contMDiffAt_scalar (ha y),eventually_contMDiffAt_scalar (hb y),
      eventually_eventually_nhds.mpr (he y)] with z h₁ h₂ h₃
    exact cross_of_dense hp hs ht (ha z) (hb z) h₁ h₂ (he z) h₃)
  exact ⟨F,fun y ↦ ⟨a y,b y,hF y,he y⟩⟩

end ComplexGeometry.meromorphicFunctions
