module

public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
import ComplexGeometry.Manifold.OneForm.Holomorphic.Coordinates
import ComplexGeometry.Manifold.Canonical.Section.PowerLocal
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic

/-!
# The wedge of holomorphic one-forms on a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : Basis (Fin 2) ℂ E)

theorem powerCoeff_wedge (α β : X → E →L[ℂ] ℂ) (a x : X) :
    powerCoeff E 1 (fun y ↦ planeWedge e (α y).toLinearMap (β y).toLinearMap) a x =
      planeWedge e (chartCovector α a x).toLinearMap (chartCovector β a x).toLinearMap := by
  unfold powerCoeff transition
  rw [zpow_one]
  exact (planeWedge_comp e (α x).toLinearMap (β x).toLinearMap
    (tangentCoordChange 𝓘(ℂ,E) a x x).toLinearMap).symm

variable [FiniteDimensional ℂ E]

theorem wedge_mem (α β : holomorphicOneForms E X) :
    (fun x ↦ planeWedge e (α.val x).toLinearMap (β.val x).toLinearMap) ∈
      canonicalPower E X 1 := by
  apply mem_canonicalPower_iff_at_self.mpr
  intro a
  have hα := contMDiffAt_apply α (mem_chart_source E a)
  have hβ := contMDiffAt_apply β (mem_chart_source E a)
  apply (((hα (e 0)).mul (hβ (e 1))).sub
    ((hα (e 1)).mul (hβ (e 0)))).congr_of_eventuallyEq
  exact Eventually.of_forall (powerCoeff_wedge e α.val β.val a)

/-- The first argument gives the first row of the two-by-two determinant.
The result uses the canonical frame of the same ordered basis. -/
def wedge : holomorphicOneForms E X →ₗ[ℂ] holomorphicOneForms E X →ₗ[ℂ] canonicalPower E X 1 where
  toFun α :=
    { toFun := fun β ↦ ⟨_,wedge_mem e α β⟩
      map_add' := by
        intro β γ
        apply Subtype.ext
        funext x
        simp [planeWedge]
        ring
      map_smul' := by
        intro z β
        apply Subtype.ext
        funext x
        simp [planeWedge]
        ring }
  map_add' := by
    intro α β
    apply LinearMap.ext
    intro γ
    apply Subtype.ext
    funext x
    simp [planeWedge]
    ring
  map_smul' := by
    intro z α
    apply LinearMap.ext
    intro β
    apply Subtype.ext
    funext x
    simp [planeWedge]
    ring

theorem wedge_apply (α β : holomorphicOneForms E X) (x : X) :
    (wedge e α β).val x = α.val x (e 0) * β.val x (e 1) - α.val x (e 1) * β.val x (e 0) := rfl

theorem wedge_swap (α β : holomorphicOneForms E X) :
    wedge e β α = -wedge e α β :=
  Subtype.ext (funext fun x ↦ planeWedge_swap e (α.val x).toLinearMap (β.val x).toLinearMap)

@[simp] theorem wedge_self (α : holomorphicOneForms E X) : wedge e α α = 0 := by
  apply Subtype.ext
  funext x
  rw [wedge_apply,mul_comm,sub_self]
  rfl

theorem wedge_eq_zero_iff (α β : holomorphicOneForms E X) :
    wedge e α β = 0 ↔ ∀ x v w, α.val x v * β.val x w = α.val x w * β.val x v := by
  constructor
  · intro h x
    apply (planeWedge_eq_zero_iff e (α.val x).toLinearMap (β.val x).toLinearMap).mp
    exact congrFun (congrArg Subtype.val h) x
  · intro h
    exact Subtype.ext (funext fun x ↦
      (planeWedge_eq_zero_iff e (α.val x).toLinearMap (β.val x).toLinearMap).mpr (h x))

end ComplexGeometry.holomorphicOneForms
