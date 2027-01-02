module

public import ComplexGeometry.Surface.ProjectivePlane.Hyperplane
public import ComplexGeometry.LineBundle.Pullback.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The two coordinates of a pencil of lines in the plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)

/-- The i-th coordinate on a copy of the projective plane. -/
def coordinate (i : Fin 3) : (hyperplane.pullback e.contMDiff).sections :=
  hyperplane.pullbackSections e.contMDiff (coordinateSection i)

theorem coordinate_ne_zero_iff (i : Fin 3) (x : X) :
    (coordinate e i).val x ≠ 0 ↔ e x ∈ (affine i).source :=
  coordinateSection_ne_zero_iff i (e x)

theorem coordinate_ratio (i j : Fin 3) (x : X) :
    (coordinate e i).val x / (coordinate e j).val x = (e x).rep i / (e x).rep j := by
  have hn : (e x).rep (hyperplane.indexAt (e x)) ≠ 0 := hyperplane.mem_domain (e x)
  exact div_div_div_cancel_right₀ hn _ _

theorem coefficient_coordinate (i j : Fin 3) (x : X) :
    (hyperplane.pullback e.contMDiff).coeff (coordinate e i).val j x =
      (e x).rep i / (e x).rep j :=
  hyperplane_coeff i j (e x)

/-- The center is the point [1:0:0]. -/
def pencilCenter : X := e.symm ((affine 0).symm 0)

@[simp] theorem pencilCenter_image : e (pencilCenter e) = (affine 0).symm 0 :=
  e.apply_symm_apply _

theorem coordinate_at_center (i : Fin 3) :
    (coordinate e i).val (pencilCenter e) ≠ 0 ↔ i = 0 := by
  rw [coordinate_ne_zero_iff,pencilCenter_image,affine_symm,mem_affine_source]
  fin_cases i <;> simp [normalized]

theorem coordinate_common_iff (x : X) :
    (coordinate e 1).val x = 0 ∧ (coordinate e 2).val x = 0 ↔ x = pencilCenter e := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₀ : (coordinate e 0).val x ≠ 0 := by
      obtain ⟨i,hi⟩ := exists_mem_patch (e x)
      have h := (coordinate_ne_zero_iff e i x).mpr hi
      fin_cases i
      · exact h
      · exact (h h₁).elim
      · exact (h h₂).elim
    have ha := (coordinate_ne_zero_iff e 0 x).mp h₀
    have hz : affine 0 (e x) = 0 := by
      change (((e x).rep 1 / (e x).rep 0),((e x).rep 2 / (e x).rep 0)) = (0,0)
      rw [← coordinate_ratio,← coordinate_ratio,h₁,h₂,zero_div]
    apply e.injective
    change e x = e (pencilCenter e)
    rw [pencilCenter_image,← hz,(affine 0).left_inv ha]
  · rintro rfl
    exact ⟨not_ne_iff.mp (fun h ↦ one_ne_zero ((coordinate_at_center e 1).mp h)),
      not_ne_iff.mp (fun h ↦ (by decide : (2 : Fin 3) ≠ 0) ((coordinate_at_center e 2).mp h))⟩

end ComplexGeometry.ProjectivePlane
