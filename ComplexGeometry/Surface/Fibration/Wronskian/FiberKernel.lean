module

public import ComplexGeometry.Surface.Fibration.Wronskian.Section
public import ComplexGeometry.LineBundle.Section.Differential.BracketRatio
public import ComplexGeometry.LineBundle.Section.Differential.BracketPullback
public import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# The kernel along a connected smooth fiber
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
variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {i : Y → X} {b : B}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hc : ∀ y, p (i y) = b)
  (hr : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i y)))

include hc hr

/-- At a submersion point, a covector with zero wedge against the
projection differential vanishes along the fiber. -/
theorem sectionBracket_eq_zero_on_fiber (h : relativeWronskian hp e s t = 0)
    (y : Y) :
    sectionBracket (L.pullbackSections hi s) (L.pullbackSections hi t) y = 0 := by
  have hz : planeWedge e (modelDifferential E ℂ p (i y)) (sectionBracket s t (i y)) = 0 :=
    congrArg (fun u : (L.wronskianLine hp).sections ↦ u.val (i y)) h
  have hs : Surjective (modelDifferential E ℂ p (i y)) := hr y
  obtain ⟨v,hv⟩ := hs 1
  have he := (planeWedge_eq_zero_iff _ _ _).mp hz
  rw [sectionBracket_pullback]
  ext w
  have hw : modelDifferential E ℂ p (i y) (modelDifferential F E i y w) = 0 :=
    DFunLike.congr_fun (modelDifferential_comp_of_constant hi hp hc y) w
  have hh := he v (modelDifferential F E i y w)
  rw [hv,hw,one_mul,zero_mul] at hh
  exact hh

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] [PreconnectedSpace Y]

theorem eq_smul_on_fiber_of_relativeWronskian_eq_zero (h : relativeWronskian hp e s t = 0)
    {y : Y} (hs : s.val (i y) ≠ 0) :
    L.pullbackSections hi t = (t.val (i y) / s.val (i y)) • L.pullbackSections hi s :=
  eq_smul_of_sectionBracket_zero _ _ (x := y) hs
    (sectionBracket_eq_zero_on_fiber hp e s t hi hc hr h)

end ComplexGeometry.LineCocycle
