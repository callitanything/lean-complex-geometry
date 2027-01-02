module

import ComplexGeometry.Divisor.Residual.CancelSectionGerm
public import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity

/-!
# Vanishing along a subdivisor and division up to the residual ideal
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

/-- Membership of the section in the product of the ideal of the
given equation and the module. This tests the entire thickening. -/
def VanishesOn (u : moduleCohomology A 0) (a : K.sections) : Prop :=
  ∀ x, ∃ v : moduleStalk A x, cohomologyZeroGerm A x u = sectionGerm a x • v

theorem vanishesOn_of_nowhere_zero (u : moduleCohomology A 0) (ha : ∀ x, a.val x ≠ 0) :
    VanishesOn u a := by
  intro y
  have hu := (holomorphicGerms.isUnit_iff (sectionGerm a y)).mpr (by
    rw [value_sectionGerm]
    exact ha y)
  exact ⟨hu.unit⁻¹ • cohomologyZeroGerm A y u,(smul_inv_smul hu.unit _).symm⟩

theorem IsDivisorLine.vanishesOn_iff (H : IsDivisorLine s A) :
    VanishesOn u s ↔ u = 0 := by
  constructor
  · intro h
    apply ext_cohomologyZeroGerm
    intro y
    obtain ⟨v,hv⟩ := h y
    obtain ⟨e,he⟩ := H.exists_generator y
    obtain ⟨f,rfl⟩ := he.generates v
    rw [hv,← mul_smul,map_zero,he.annihilator]
    exact dvd_mul_right _ _
  · rintro rfl y
    exact ⟨0,by rw [map_zero,smul_zero]⟩

theorem VanishesOn.exists_zero_residual (h : VanishesOn u a)
    (H : IsDivisorLine s A) (hu : u ≠ 0) (he : b.mapSections a = s) :
    ∃ x, b.val x = 0 := by
  by_contra! hn
  apply hu
  apply H.vanishesOn_iff.mp
  intro y
  obtain ⟨v,hv⟩ := h y
  have hb := (holomorphicGerms.isUnit_iff (sectionGerm b y)).mpr
    ((value_sectionGerm b y).trans_ne (hn y))
  refine ⟨hb.unit⁻¹ • v,?_⟩
  rw [← he,sectionGerm_mapSections,mul_smul]
  exact hv.trans (congrArg (sectionGerm a y • ·) (smul_inv_smul hb.unit v).symm)

theorem IsDivisorGenerator.residual_coeff {e : moduleStalk A x}
    (h : IsDivisorGenerator s e) (he : b.mapSections a = s) (hd : Dense {y | s.val y ≠ 0})
    {v w : moduleStalk A x} (hv : sectionGerm a x • v = sectionGerm a x • w) :
    sectionGerm b x ∣ h.coeff v - h.coeff w := by
  rw [← dvd_sectionGerm_mul_iff he hd,mul_sub,← h.smul_eq_iff,mul_smul,mul_smul,
    h.coeff_smul,h.coeff_smul,hv]

theorem IsDivisorGenerator.residual_eval {e : moduleStalk A x}
    (h : IsDivisorGenerator s e) (he : b.mapSections a = s) (hd : Dense {y | s.val y ≠ 0})
    (hx : s.val x = 0) (hb : b.val x = 0)
    {v w : moduleStalk A x} (hv : sectionGerm a x • v = sectionGerm a x • w) :
    h.eval hx v = h.eval hx w := by
  obtain ⟨g,hg⟩ := h.residual_coeff he hd hv
  change value (h.coeff v) = value (h.coeff w)
  rw [← sub_eq_zero,← map_sub,hg,map_mul,value_sectionGerm,hb,zero_mul]

end LineCocycle

end ComplexGeometry
