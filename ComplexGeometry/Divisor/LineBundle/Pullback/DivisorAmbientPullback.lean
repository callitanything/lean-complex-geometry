module

public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullback
public import ComplexGeometry.LineBundle.Cohomology.Basic
import ComplexGeometry.LineBundle.Stalk.LineStalkScalars
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism

/-!
# Compatibility with restriction from the ambient manifold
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

variable (F : DivisorFrames s (divisorModule s K))
  {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace Y] [ChartedSpace D Y] {p : Y → M}
  (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ p) (hz : ∀ y, s.val (p y) = 0)

theorem eval_projection (i : M) (hx : x ∈ U) (h : s.val x = 0) (a : K.sectionsOn U) :
    (F.generator i x).eval h
      (moduleGerm (divisorModule s K) hx ((divisorProjection s K).val.app (op U) a)) =
    a.val ⟨x,hx⟩ * (F.generator i x).eval h (divisorGerm s K x 1) := by
  let v := moduleGerm K.moduleSheaf hx a
  have he : moduleGerm (divisorModule s K) hx ((divisorProjection s K).val.app (op U) a) =
      divisorGerm s K x (K.stalkEquiv x v) := by
    erw [← moduleStalkMap_germ (divisorProjection s K) hx a]
    change _ = moduleStalkMap _ _ ((K.stalkEquiv x).symm (K.stalkEquiv x v))
    rw [LinearEquiv.symm_apply_apply]
  rw [he,divisorGerm_eq_smul,IsDivisorGenerator.eval_smul]
  rw [value_stalkEquiv_moduleGerm K hx a]

/-- Restricting an ambient line before pullback does not change the result. -/
def ambientIso : (K.pullback hp).Iso (F.pullback hp hz) where
  hom := by
    let c := fun y ↦ F.eval (hz y) (divisorGerm s K (p y) 1)
    refine ⟨c,((K.pullback hp).mem_hom_iff_at_index _).mpr ?_⟩
    intro z
    let j := K.indexAt (p z)
    let W := K.domain j
    let a := K.localFrame (show W ≤ K.domain j from le_rfl)
    let b := (divisorProjection s K).val.app (op W) a
    have hw : p z ∈ W := K.mem_domain _
    have hr := F.regular_eval hp hz (F.mem_domain _) (isStalkSectionAt_sectionFamily b hw)
    apply hr.congr_of_eventuallyEq
    filter_upwards [(hp z).continuousAt.eventually (W.isOpen.mem_nhds hw)] with y hy
    rw [sectionFamily_apply b hy,F.eval_projection _ hy (hz y) a]
    change (F.pullback hp hz).coeff (fun y ↦ F.eval (hz y) (divisorGerm s K (p y) 1)) (p z) y /
      K.factor (K.indexAt (p y)) j (p y) = K.factor j (K.indexAt (p y)) (p y) * _
    rw [F.pullback_coeff hp hz (p z) (fun x ↦ divisorGerm s K x 1) y,div_eq_mul_inv,
      K.factor_inv (K.mem_domain _) hy,mul_comm]
  ne_zero y := ((F.generator (p y) (p y)).eval_ne_zero_iff (hz y) _).mpr
    (isDivisorGenerator_one K s (p y))

theorem ambientIso_sections (u : K.cohomology 0) :
    (F.ambientIso hp hz).hom.mapSections (K.pullbackSections hp (K.cohomologyZero u)) =
      F.pullbackSections hp hz (moduleCohomologyMap 0 (divisorProjection s K) u) := by
  apply Subtype.ext
  funext y
  rw [Hom.mapSections_apply,K.pullbackSections_apply,F.pullbackSections_apply,
    cohomologyZeroGerm_naturality]
  let a : K.sectionsOn ⊤ := moduleCohomologyZero K.moduleSheaf u
  have hx : p y ∈ (⊤ : Opens M) := mem_univ _
  change F.eval (hz y) (divisorGerm s K (p y) 1) * (K.sectionsTopEquiv.symm a).val (p y) =
    (F.generator (p y) (p y)).eval (hz y) (moduleStalkMap _ (divisorProjection s K)
      (moduleGerm K.moduleSheaf hx a))
  erw [moduleStalkMap_germ (divisorProjection s K) hx a,F.eval_projection (p y) hx (hz y) a]
  rw [mul_comm]
  have he := K.sectionsTopEquiv_apply (K.sectionsTopEquiv.symm a) ⟨p y,hx⟩
  rw [LinearEquiv.apply_symm_apply] at he
  exact congrArg (· * _) he.symm

end DivisorFrames

end LineCocycle

end ComplexGeometry
