module

public import ComplexGeometry.LineBundle.Section.Differential.ChartBracket
public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceParameterChange

/-!
# The relative Wronskian in surface coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : Basis (Fin 2) ℂ E) (s t : L.sections)

variable (L) in
/-- The relative canonical line tensored by the square of the given line.
It is defined also at the critical locus. -/
abbrev wronskianLine : LineCocycle E X (B × (X × ι)) :=
  ((canonicalLine ℂ B).pullback hp).homLine ((canonicalLine E X).tensor (L.power 2))

omit [FiniteDimensional ℂ E] in
private theorem planeWedge_smul (q r : E →ₗ[ℂ] ℂ) (c u : ℂ) :
    planeWedge e (c • q) (u • r) = c * u * planeWedge e q r := by
  simp only [planeWedge,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem wronskianLine_coeff {a x : X} (hx : x ∈ (chartAt E a).source)
    (hi : x ∈ L.domain (L.indexAt a)) (hb : p x ∈ (chartAt ℂ (p a)).source) :
    (L.wronskianLine hp).coeff
      (fun z ↦ planeWedge e (modelDifferential E ℂ p z) (sectionBracket s t z))
      ((L.wronskianLine hp).indexAt a) x =
    planeWedge e (chartDifferential E ℂ (curveParameter (p a) ∘ p) a x)
      (chartBracket s t a x) := by
  let T := (preferredToChart hx).symm.toLinearMap
  have hv : (transition ℂ (p x) (p a) (p x))⁻¹ = transition ℂ (p a) (p x) (p x) :=
    (canonicalLine ℂ B).factor_inv ((canonicalLine ℂ B).mem_domain (p x)) hb
  rw [chartDifferential_curveParameter_comp hp hx hb,chartBracket_eq s t hx hi]
  change (transition ℂ (p x) (p a) (p x) ^ (-1 : ℤ) *
    (transition E x a x * L.factor (L.indexAt x) (L.indexAt a) x ^ (2 : ℤ))) *
    planeWedge e (modelDifferential E ℂ p x) (sectionBracket s t x) = _
  rw [zpow_neg_one,hv,show transition E x a x = T.det from rfl]
  rw [planeWedge_smul,planeWedge_comp]
  rw [show L.factor (L.indexAt x) (L.indexAt a) x ^ (2 : ℤ) =
    L.factor (L.indexAt x) (L.indexAt a) x ^ (2 : ℕ) by simp]
  unfold T
  ring

end ComplexGeometry.LineCocycle
