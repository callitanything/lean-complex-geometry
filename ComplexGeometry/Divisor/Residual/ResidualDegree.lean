module

public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorCurveDegree
public import ComplexGeometry.Divisor.Residual.ResidualHom

/-!
# A degree bound from the nonzero divided section on a smooth curve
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
  {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C] {p : C → M}
  (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ p) (hb : ∀ y, b.val (p y) = 0)

theorem degree_le_of_residualHom_ne_zero (hn : h.residualHom F he hd hp hb ≠ 0) :
    K.degreeOnCurve hp ≤ F.degreeOnCurve hp (fun y ↦ zero_of_residual he (hb y)) := by
  have hdeg := nonneg_degree_of_section hn
  rw [degree_homLine] at hdeg
  exact sub_nonneg.mp hdeg

theorem generates_of_residualHom_ne_zero (hn : h.residualHom F he hd hp hb ≠ 0)
    (hle : F.degreeOnCurve hp (fun y ↦ zero_of_residual he (hb y)) ≤ K.degreeOnCurve hp)
    (y : C) : IsDivisorGenerator s (h.division (p y)) := by
  apply (h.residualHom_ne_zero_iff F he hd hp hb y).mp
  apply nowhere_zero_of_degree_nonpos hn
  rw [degree_homLine]
  exact sub_nonpos.mpr hle

theorem generates_of_degree_nonpos (ha : ∀ x, a.val x ≠ 0)
    (hn : h.residualHom F he hd hp hb ≠ 0)
    (hle : F.degreeOnCurve hp (fun y ↦ zero_of_residual he (hb y)) ≤ 0)
    (y : C) : IsDivisorGenerator s (cohomologyZeroGerm A (p y) u) := by
  have hk : K.pullbackSections hp a ≠ 0 := fun hz ↦ ha (p y)
    (congrFun (congrArg Subtype.val hz) y)
  rw [← h.smul_division]
  apply (h.generates_of_residualHom_ne_zero F he hd hp hb hn
    (hle.trans (nonneg_degree_of_section hk)) y).smul_of_unit
  exact (holomorphicGerms.isUnit_iff _).mpr ((value_sectionGerm a _).trans_ne (ha _))

end VanishesOn

end LineCocycle

end ComplexGeometry
