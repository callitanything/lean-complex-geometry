module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientLift
import ComplexGeometry.LineBundle.Exponential.Kernel
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Integral lifts on tubes for a class with exponential pulled back from the base
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

namespace PicardGroup

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)

theorem exists_trivial_tube (a : PicardGroup F B) (b : B) :
    ∃ U : Opens B, b ∈ U ∧
      pullback (contMDiff_subtypeVal (U := Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U))
        (pullback hp a) = 1 := by
  obtain ⟨L, rfl⟩ := exists_presentation a
  let U := L.domain (L.indexAt b)
  refine ⟨U, L.mem_domain b, ?_⟩
  rw [pullback_picardClass, pullback_picardClass]
  apply (LineCocycle.picardClass_eq_one_iff _).mpr
  let K := L.pullback hp
  have hU : Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U ≤ K.domain (L.indexAt b) := le_rfl
  exact ⟨K.localFrame hU, K.localFrame_ne_zero hU⟩

variable [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]

/-- No global logarithm on the base is required. -/
theorem locallyFromCoefficients_of_exponentialClass
    {x : holomorphicCohomology E X 1} {a : PicardGroup F B}
    (h : exponentialClass x = pullback hp a) :
    LocallyFromCoefficients (⟨p, hp.continuous⟩ : C(X, B))
      (Int.castRingHom ℂ).toAddMonoidHom x := by
  intro b
  obtain ⟨U, hb, hU⟩ := exists_trivial_tube hp a b
  let : ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U) :=
    DirectImage.paracompact_open _
  have hz : exponentialClass (holomorphicCohomologyPullback
      (contMDiff_subtypeVal (U := Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U)) 1 x) = 1 := by
    rw [exponentialClass_pullback, h]
    exact hU
  obtain ⟨y, hy⟩ := (exponentialClass_eq_one_iff _).mp hz
  refine ⟨U, hb, ?_, ?_⟩
  · exact (SingularEdge.sheaf (X := TopCat.of ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U))
      (locallyContractible_of_real_model E ↥(Opens.comap (⟨p, hp.continuous⟩ : C(X, B)) U)) ℤ 1).symm y
  · exact hy.symm

end PicardGroup

end ComplexGeometry
