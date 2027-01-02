module

import ComplexGeometry.Surface.Fibration.Ramification.CriticalValues
import ComplexGeometry.Surface.Fibration.Ramification.Division
public import ComplexGeometry.Surface.Fibration.Ramification.RelativeTangent
import ComplexGeometry.Divisor.Equation.LocalPresentation
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
import ComplexGeometry.LineBundle.Section.Tangent.Extension
import ComplexGeometry.Surface.Fibration.Ramification.Chart

/-!
# The relative tangent line as a holomorphic map to the tangent bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hS : S = p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)})

theorem dense_verticalRamificationSection :
    Dense {x | (verticalRamificationSection hp hs S).val x ≠ 0} :=
  dense_weightedSection (L := fun b : S ↦ fiberRamificationLine hp hs b.val)
    (s := fun b ↦ fiberRamificationSection hp hs b.val) (fun _ ↦ 1)
    (fun b ↦ (compact_fiberRamificationSection hp hs b.val).dense)

include hS in
/-- Canceling the repeated components gives a map to the tangent
bundle. Its product with the ramification section is the contracted
differential, even at points of the divisor. -/
theorem exists_relativeTangent_map :
    let L := relativeTangentLine hp hs S
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      (∀ x, (p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) → V x ≠ 0) ∧
      ∀ x, (verticalRamificationSection hp hs S).val x • (V x : E) =
        surfaceVector e (modelDifferential E ℂ p x) := by
  let R := verticalRamificationLine hp hs S
  let s := verticalRamificationSection hp hs S
  let Z := fun z ↦ (s.val z)⁻¹ • surfaceVector e (modelDifferential E ℂ p z)
  let P (x : X) (w : E) := ((p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) → w ≠ 0) ∧
    s.val x • w = surfaceVector e (modelDifferential E ℂ p x)
  let L := relativeTangentLine hp hs S
  have hd : Dense {x | s.val x ≠ 0} := dense_verticalRamificationSection hp hs S
  suffices h : ∀ x, ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ P x (W x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ {z | s.val z ≠ 0} →
        W y = L.factor (L.indexAt x) (L.indexAt y) y • chartVelocity Z x y by
    obtain ⟨V,hV,hP,_⟩ := L.exists_tangent_map_of_chart_extensions hd Z P h
    exact ⟨V,hV,fun x ↦ (hP x).1,fun x ↦ (hP x).2⟩
  intro x
  obtain ⟨W,hW,h₀,he⟩ := exists_verticalRamification_cancellation hp hs S e hS x
  refine ⟨W,hW,⟨h₀,?_⟩,?_⟩
  · have hx := he.self_of_nhds
    rwa [coeff_indexAt, relativeDifferential_self hp] at hx
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    (hp x).continuousAt.eventually
      ((chartAt ℂ (p x)).open_source.mem_nhds (mem_chart_source ℂ (p x))),
    (R.domain _).isOpen.eventually_mem (R.mem_domain x), he] with y hy hb hr hey
  exact fun hn ↦ relativeDifferential_division hp e s hy hb hr hn hey

end ComplexGeometry
