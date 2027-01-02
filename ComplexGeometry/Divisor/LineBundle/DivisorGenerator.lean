module

public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# Local generators and fiber coordinates for lines on effective divisors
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

/-- A generator with precisely the annihilator prescribed by the local equation. -/
structure IsDivisorGenerator (s : L.sections) (e : moduleStalk A x) : Prop where
  generates : ∀ v, ∃ u : holomorphicGerms E x, v = u • e
  annihilator : ∀ u : holomorphicGerms E x, u • e = 0 ↔ sectionGerm s x ∣ u

namespace IsDivisorGenerator

variable {e : moduleStalk A x} (h : IsDivisorGenerator s e)

include h in
theorem smul_eq_iff (u v : holomorphicGerms E x) :
    u • e = v • e ↔ sectionGerm s x ∣ u - v := by
  rw [← h.annihilator,sub_smul,sub_eq_zero]

include h in
theorem value_eq (hx : s.val x = 0) {u v : holomorphicGerms E x} (he : u • e = v • e) :
    value u = value v := by
  obtain ⟨w,hw⟩ := (h.smul_eq_iff u v).mp he
  rw [← sub_eq_zero,← map_sub,hw,map_mul,value_sectionGerm,hx,zero_mul]

/-- Choose a representative of the coefficient modulo the defining equation. -/
def coeff (v : moduleStalk A x) : holomorphicGerms E x := (h.generates v).choose

theorem coeff_smul (v : moduleStalk A x) : h.coeff v • e = v :=
  (h.generates v).choose_spec.symm

theorem value_coeff_smul (hx : s.val x = 0) (u : holomorphicGerms E x) :
    value (h.coeff (u • e)) = value u := h.value_eq hx (h.coeff_smul _)

/-- Evaluation at a point of the support in this frame. -/
def eval (hx : s.val x = 0) : moduleStalk A x →ₗ[ℂ] ℂ where
  toFun v := value (h.coeff v)
  map_add' v w := by
    rw [← map_add]
    apply h.value_eq hx
    rw [add_smul,h.coeff_smul,h.coeff_smul,h.coeff_smul]
  map_smul' c v := by
    change value _ = value (constants E x c) * value (h.coeff v)
    rw [← map_mul]
    apply h.value_eq hx
    rw [mul_smul,h.coeff_smul,h.coeff_smul,constants_smul_moduleStalk]

@[simp] theorem eval_smul_self (hx : s.val x = 0) (u : holomorphicGerms E x) :
    h.eval hx (u • e) = value u := h.value_coeff_smul hx u

@[simp] theorem eval_self (hx : s.val x = 0) : h.eval hx e = 1 :=
  (congrArg (h.eval hx) (one_smul (↥(holomorphicGerms E x)) e).symm).trans
    ((h.eval_smul_self hx _).trans (map_one value))

theorem eval_smul (hx : s.val x = 0) (u : holomorphicGerms E x) (v : moduleStalk A x) :
    h.eval hx (u • v) = value u * h.eval hx v := by
  obtain ⟨w,rfl⟩ := h.generates v
  rw [← mul_smul,h.eval_smul_self,h.eval_smul_self,map_mul]

include h in
theorem smul_of_unit {u : holomorphicGerms E x} (hu : IsUnit u) :
    IsDivisorGenerator s (u • e) := by
  constructor
  · intro v
    obtain ⟨w,rfl⟩ := h.generates v
    obtain ⟨t,ht⟩ := (show u ∣ w from hu.dvd)
    exact ⟨t,by rw [← mul_smul,mul_comm,← ht]⟩
  · intro v
    rw [← mul_smul,h.annihilator,hu.dvd_mul_right]

include h in
theorem subsingleton_of_ne_zero (hx : s.val x ≠ 0) : Subsingleton (moduleStalk A x) := by
  have hu := (holomorphicGerms.isUnit_iff (sectionGerm s x)).mpr (by simpa)
  have hz (v : moduleStalk A x) : v = 0 := by
    obtain ⟨u,rfl⟩ := h.generates v
    exact (h.annihilator _).mpr hu.dvd
  exact ⟨fun v w ↦ (hz v).trans (hz w).symm⟩

end IsDivisorGenerator

end LineCocycle

end ComplexGeometry
