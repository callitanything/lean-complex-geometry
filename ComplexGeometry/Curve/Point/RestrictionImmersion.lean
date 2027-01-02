module

import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullback

/-!
# A simple zero after restriction detects injectivity of the differential
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

namespace DivisorFrames

variable (F : DivisorFrames s A)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  {p : Y → M} (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ p) (hz : ∀ y, s.val (p y) = 0)
  {u : moduleCohomology A 0} {b : Y}

omit [IsManifold 𝓘(ℂ) ∞ Y] in
/-- A coefficient after restriction is locally the pullback of a
holomorphic function on the ambient space. -/
theorem exists_local_function (u : moduleCohomology A 0) (b : Y) :
    ∃ f : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (p b) ∧
      (F.pullback hp hz).coeff (F.pullbackSections hp hz u).val (p b) =ᶠ[𝓝 b] f ∘ p := by
  obtain ⟨f,hf⟩ := (isStalkSectionAt_cohomologyZeroGerm u (p b)).exists_smul
    (F.regular (p b)) ((F.generator (p b) (p b)).generates _)
  obtain ⟨ha,_⟩ := hf.self_of_nhds
  refine ⟨f,ha,?_⟩
  filter_upwards [(hp b).continuousAt.eventually hf] with z h
  obtain ⟨hz',he⟩ := h
  erw [F.pullback_coeff hp hz (p b) (fun x ↦ cohomologyZeroGerm A x u) z,
    he,IsDivisorGenerator.eval_smul_self,value_ofFun]
  rfl

theorem injective_mfderiv_of_pointSection (h : IsPointSection (F.pullbackSections hp hz u) b) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) p b) := by
  obtain ⟨f,hf,he⟩ := F.exists_local_function hp hz u b
  have ho : curveOrderAt (f ∘ p) b = 1 := (curveOrderAt_congr he).symm.trans h.simple
  have hzero : (f ∘ p) b = 0 := by
    rw [← he.eq_of_nhds,coeff,h.at_point,mul_zero]
  have hs := (curveOrderAt_eq_one_iff_surjective (hf.comp b (hp b)) hzero).mp ho
  have hi : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f ∘ p) b) :=
    LinearMap.injective_iff_surjective (f := (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f ∘ p) b).toLinearMap) |>.mpr hs
  rw [mfderiv_comp b (hf.mdifferentiableAt (by simp)) ((hp b).mdifferentiableAt (by simp))] at hi
  exact fun _ _ h ↦ hi (congrArg (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f (p b)) h)

theorem unique_fiber_of_pointSection (h : IsPointSection (F.pullbackSections hp hz u) b)
    (y : Y) (hy : p y = p b) : y = b := by
  by_contra hn
  have ht := (F.pullbackSections_ne_zero_iff hp hz u y).mp (h.away _ hn)
  rw [hy] at ht
  exact ((F.pullbackSections_ne_zero_iff hp hz u b).mpr ht) h.at_point

end DivisorFrames

end LineCocycle

end ComplexGeometry
