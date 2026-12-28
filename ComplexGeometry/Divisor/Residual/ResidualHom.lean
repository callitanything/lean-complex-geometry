module

public import ComplexGeometry.Divisor.Residual.ResidualValue
public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorCurveDegree

/-!
# The divided section along a map into the residual support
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
variable {a : K.sections} {b : K.Hom L}
variable {u : moduleCohomology A 0}

namespace VanishesOn

variable (h : VanishesOn u a) (F : DivisorFrames s A)
  (he : b.mapSections a = s) (hd : Dense {y | s.val y ≠ 0})
  {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace Y] [ChartedSpace D Y] {p : Y → M}
  (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ p) (hb : ∀ y, b.val (p y) = 0)

/-- Division by an equation of a subdivisor, restricted to a smooth
source in the support of the complementary divisor. -/
def residualHom : (K.pullback hp).Hom
    (F.pullback hp (fun y ↦ zero_of_residual he (hb y))) := by
  let hz := fun y ↦ zero_of_residual he (hb y)
  refine ⟨fun y ↦ F.eval (hz y) (h.division (p y)),((K.pullback hp).mem_hom_iff_at_index _).mpr ?_⟩
  intro z
  obtain ⟨g,hg,_,hh⟩ := h.eval_division_coeff F he hd (p z)
  apply (hg.comp z (hp z)).congr_of_eventuallyEq
  filter_upwards [(hp z).continuousAt.eventually hh,(hp z).continuousAt.eventually
    ((K.domain _).isOpen.mem_nhds (K.mem_domain (p z)))] with y hy hi
  erw [F.pullback_coeff hp hz (p z) h.division y,hy (hb y)]
  exact mul_div_cancel_left₀ _ (K.factor_ne_zero (K.mem_domain _) hi)

theorem residualHom_apply (y : Y) :
    (h.residualHom F he hd hp hb).val y =
      F.eval (zero_of_residual he (hb y)) (h.division (p y)) := rfl

theorem residualHom_mapSections :
    (h.residualHom F he hd hp hb).mapSections (K.pullbackSections hp a) =
      F.pullbackSections hp (fun y ↦ zero_of_residual he (hb y)) u := by
  apply Subtype.ext
  funext y
  rw [Hom.mapSections_apply,residualHom_apply,pullbackSections_apply,
    DivisorFrames.pullbackSections_apply,← h.smul_division (p y)]
  exact (mul_comm _ _).trans (by rw [DivisorFrames.eval,IsDivisorGenerator.eval_smul,
    value_sectionGerm])

theorem residualHom_ne_zero_iff (y : Y) :
    (h.residualHom F he hd hp hb).val y ≠ 0 ↔ IsDivisorGenerator s (h.division (p y)) :=
  (F.generator (p y) (p y)).eval_ne_zero_iff (zero_of_residual he (hb y)) _

end VanishesOn

end LineCocycle

end ComplexGeometry
