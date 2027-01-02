module

import ComplexGeometry.Topology.Plane.AxisSlitCover
import ComplexGeometry.Topology.Plane.FiniteAxis
import ComplexGeometry.Fibration.Plane.PunctureChart
public import Mathlib.Analysis.Complex.Basic
public import ComplexGeometry.Curve.Sphere.Inversion
public import ComplexGeometry.Topology.Plane.PlaneCover
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Two planes through a prescribed point of a punctured sphere
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

theorem nonempty_planeCover_finite {S : Set (ℝ × ℝ)} (hs : S.Finite)
    (b : ↥(Sᶜ : Set (ℝ × ℝ))) : Nonempty (PlaneCover b) := by
  classical
  obtain ⟨e, D, hD, he⟩ := exists_homeomorph_finite_axis (hs.insert b.val)
  let A : Set ℝ := Prod.fst '' (e '' S)
  have hA : A.Finite := (hs.image e).image Prod.fst
  have haxis (x : ℝ × ℝ) (hx : x ∈ insert b.val S) : (e x).2 = 0 := by
    have hm : e x ∈ D ×ˢ ({0} : Set ℝ) := he ▸ ⟨x, hx, rfl⟩
    exact hm.2
  have himage : e '' S = A ×ˢ ({0} : Set ℝ) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨e x, ⟨x, hx, rfl⟩, rfl⟩, haxis x (mem_insert_of_mem b.val hx)⟩
    · rintro ⟨⟨q, ⟨x, hx, rfl⟩, hq⟩, hp⟩
      refine ⟨x, hx, ?_⟩
      apply Prod.ext
      · exact hq
      · exact (haxis x (mem_insert_of_mem b.val hx)).trans hp.symm
  let ee : ↥(Sᶜ : Set (ℝ × ℝ)) ≃ₜ ↥((A ×ˢ ({0} : Set ℝ))ᶜ) :=
    e.subtype (fun x ↦ by
      change x ∉ S ↔ e x ∉ A ×ˢ ({0} : Set ℝ)
      rw [← himage]
      simp only [mem_image, not_exists, not_and]
      exact ⟨fun h y hy hyx ↦ h (e.injective hyx ▸ hy),
        fun h hx ↦ h x hx rfl⟩)
  have hb : (e b.val).1 ∉ A := by
    rintro ⟨q, ⟨x, hx, rfl⟩, hq⟩
    have heq : e x = e b.val := Prod.ext hq
      ((haxis x (mem_insert_of_mem b.val hx)).trans
        (haxis b.val (mem_insert b.val S)).symm)
    exact b.property (e.injective heq ▸ hx)
  exact PlaneCover.nonempty_of_homeomorph ee b (nonempty_planeCover_axis hA.isClosed (ee b) hb)

theorem nonempty_planeCover_complex {S : Set ℂ} (hs : S.Finite)
    (b : ↥(Sᶜ : Set ℂ)) : Nonempty (PlaneCover b) := by
  let e : ℂ ≃ₜ (ℝ × ℝ) := Complex.equivRealProdCLM.toHomeomorph
  let T : Set (ℝ × ℝ) := e '' S
  have hT : T.Finite := hs.image e
  let ee : ↥(Sᶜ : Set ℂ) ≃ₜ ↥(Tᶜ : Set (ℝ × ℝ)) :=
    e.subtype (fun x ↦ by
      change x ∉ S ↔ e x ∉ e '' S
      simp only [mem_image, not_exists, not_and]
      exact ⟨fun h y hy hyx ↦ h (e.injective hyx ▸ hy),
        fun h hx ↦ h x hx rfl⟩)
  exact PlaneCover.nonempty_of_homeomorph ee b (nonempty_planeCover_finite hT (ee b))

theorem nonempty_planeCover_sphere {S : Set RiemannSphere} (hs : S.Finite)
    (hn : S.Nonempty) (b : ↥(Sᶜ : Set RiemannSphere)) : Nonempty (PlaneCover b) := by
  obtain ⟨A, hA, _, ⟨e⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  exact PlaneCover.nonempty_of_homeomorph e b (nonempty_planeCover_complex hA (e b))

end ComplexGeometry
