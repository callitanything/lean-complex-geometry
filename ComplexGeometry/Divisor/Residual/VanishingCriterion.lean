module

public import ComplexGeometry.Divisor.LineBundle.DivisorFrames
public import ComplexGeometry.Divisor.Residual.DivisorVanishing
import ComplexGeometry.Divisor.Residual.ResidualCoefficient
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import ComplexGeometry.Divisor.Residual.ResidualHom

/-!
# Testing vanishing on subdivisors in local generators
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

theorem IsDivisorGenerator.dvd_coeff_iff {e : moduleStalk A x}
    (g : IsDivisorGenerator s e) (he : b.mapSections a = s) (v : moduleStalk A x) :
    sectionGerm a x ∣ g.coeff v ↔ ∃ w : moduleStalk A x, v = sectionGerm a x • w := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c • e,?_⟩
    rw [← mul_smul,← hc,g.coeff_smul]
  rintro ⟨w,rfl⟩
  have hf := (g.smul_eq_iff (g.coeff (sectionGerm a x • w))
    (sectionGerm a x * g.coeff w)).mp (by rw [mul_smul,g.coeff_smul,g.coeff_smul])
  have hd : sectionGerm a x ∣ sectionGerm s x :=
    ⟨sectionGerm b x,by rw [← he,sectionGerm_mapSections]⟩
  exact (dvd_sub_left (dvd_mul_right _ (g.coeff w))).mp (hd.trans hf)

theorem vanishesOn_iff_dvd (F : DivisorFrames s A) (he : b.mapSections a = s) :
    VanishesOn u a ↔ ∀ y, sectionGerm a y ∣
      (F.generator y y).coeff (cohomologyZeroGerm A y u) :=
  forall_congr' fun _ ↦ ((F.generator _ _).dvd_coeff_iff he _).symm

theorem VanishesOn.of_tensor {ν : Type*} {N : LineCocycle E M ν} {r : N.sections}
    (h : VanishesOn u (K.tensorSections N a r)) : VanishesOn u a := by
  intro y
  obtain ⟨v,hv⟩ := h y
  rw [sectionGerm_tensorSections,mul_smul] at hv
  exact ⟨_,hv⟩

theorem VanishesOn.eval_zero (h : VanishesOn u a) (F : DivisorFrames s A) (hx : s.val x = 0)
    (ha : a.val x = 0) : F.eval hx (cohomologyZeroGerm A x u) = 0 := by
  rw [← h.smul_division,DivisorFrames.eval,IsDivisorGenerator.eval_smul,value_sectionGerm,
    ha,zero_mul]

theorem vanishesOn_of_local_coeff {ν : Type*} {N : LineCocycle E M ν} {r : N.sections}
    (F : DivisorFrames s A)
    (h : ∀ y, ∃ v w : holomorphicGerms E y,
      cohomologyZeroGerm A y u = sectionGerm a y • ((v * w) • F.frame y y) ∧
      sectionGerm r y ∣ w) :
    VanishesOn u (K.tensorSections N a r) := by
  intro y
  obtain ⟨v,w,hv,z,rfl⟩ := h y
  refine ⟨(v*z) • F.frame y y,?_⟩
  rw [hv,sectionGerm_tensorSections,mul_left_comm v (sectionGerm r y),
    mul_smul (sectionGerm a y),mul_smul (sectionGerm r y)]

end LineCocycle

end ComplexGeometry
