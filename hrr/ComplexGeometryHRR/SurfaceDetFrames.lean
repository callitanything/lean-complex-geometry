module

public import ComplexGeometryHRR.SurfaceDetNaturality
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Tangent
public import ComplexGeometry.Sheaf.Comparison.ANNS.Canonical.CanonicalLine
public import ANNS.ChapterIII.TangentBundleObject
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

@[expose] public section

/-! The determinant pairing agrees between the preferred point frame and
any overlapping chart frame. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle Matrix
open ComplexGeometry ComplexGeometry.ANNSComparison
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open TopologicalSpace IsManifold
open scoped ContDiff Manifold Matrix TensorProduct Bundle
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable (e : E ≃L[ℂ] (Fin 2 → ℂ))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- On pure tensors, the actual dual read map agrees with the same
determinant pairing in any chart. -/
theorem determinant_read_change (p x : X) (hp : x ∈ (chartAt E p).source)
    (v w : H 2) (a : ℂ) :
    Dual.express (Tangent.bundle (pure E X e)).data p x
      (determinantFiberEquiv (v ⊗ₜ[ℂ] a)) w =
    determinantFiberEquiv (((Tangent.bundle (pure E X e)).data.read p x v) ⊗ₜ[ℂ]
      (transition E x p x * a)) w := by
  let b := pure E X e
  let P := (Tangent.bundle b).data
  let := b.charted
  let := b.complex 1
  have hp' : x ∈ P.U p := hp
  have hx' : x ∈ P.U x := b.mem x
  let J := (P.transition x p x).val
  have hwrite (u : H 2) : P.write p x u = J *ᵥ u := by
    have h := Tangent.coordinate b p x hp' hx' u
    have ht : J *ᵥ u = b.velocity p x x u := h
    rw [P.transition_apply hx' hp', tangent_read_self] at h
    exact h.trans ht.symm
  have hv : J *ᵥ P.read p x v = v := by
    rw [← hwrite, P.write_read hp']
  have hd : J.det = transition E x p x := tangent_det E X e x p x (mem_chart_source E x) hp
  rw [Dual.express_apply]
  change determinantFiberEquiv (v ⊗ₜ[ℂ] a) (P.write p x w) =
    determinantFiberEquiv ((P.read p x v) ⊗ₜ[ℂ] (transition E x p x * a)) w
  rw [determinantFiberEquiv_tmul, determinantFiberEquiv_tmul, hwrite]
  have hh := determinant_pairing_change J (P.read p x v) w
  rw [hv, hd] at hh
  rw [hh]
  ring

end IndexInterop
