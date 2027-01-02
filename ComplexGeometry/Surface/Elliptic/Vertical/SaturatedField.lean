module

import ComplexGeometry.LineBundle.Section.Tangent.Quotient
import ComplexGeometry.Surface.Elliptic.Vertical.SingularSupports
import ComplexGeometry.Surface.Elliptic.Vertical.VerticalExcessExtension
public import ComplexGeometry.Surface.Elliptic.Period.PeriodData
import ComplexGeometry.Surface.Elliptic.Flow.VerticalFieldChange
public import ComplexGeometry.Surface.Elliptic.Vertical.VerticalPairing
import ComplexGeometry.Fibration.Curve.CurveSurjection

/-!
# A vertical tangent map with finitely many zeros
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)
  (S : Set B) [Fintype S] (hS : S = p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)})

include hS in
/-- The period line maps to the tangent bundle after twisting by the
excess. The equation in the last clause holds even over critical values. -/
theorem exists_saturated_field :
    let L := f.saturatedVerticalLine S D.R
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      ∀ x, (verticalExcessSection f.holomorphic f.surjective S).val x • V x =
        verticalField f.holomorphic f.surjective D.R D.U D.correction D.e (D.R.indexAt (p x)) x := by
  let T := {x | p x ∉ S}
  have hr (b : B) : b ∉ S ↔ ∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y) := by
    rw [hS]
    constructor
    · exact fun hn y hy ↦ Classical.byContradiction fun hd ↦ hn ⟨y,hd,hy⟩
    · rintro h ⟨y,hn,hy⟩
      exact hn (h y hy)
  have hd : Dense T :=
    (f.dense_regularValues.preimage (isOpenMap_of_surjective_to_curve
      f.holomorphic f.surjective)).mono fun y hy ↦ (hr (p y)).mpr hy
  let F := verticalField f.holomorphic f.surjective D.R D.U D.correction D.e
  let A := verticalExcessLine f.holomorphic f.surjective S
  let s := verticalExcessSection f.holomorphic f.surjective S
  let P (x : X) (w : E) := (p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) → w ≠ 0
  obtain ⟨V,hV,hw,he⟩ := (D.R.pullback f.holomorphic).exists_tangent_map_quotient A s F
    (fun i j y hi hj ↦ verticalField_change f.holomorphic f.surjective D.R D.U
      D.correction D.e hi hj) hd
    (fun y hy ↦ verticalExcessSection_ne_zero f.holomorphic f.surjective S hy)
    (fun i y hi ↦ holomorphic_verticalField f.holomorphic f.surjective D.R D.U
      D.correction D.e hi) P (by
      intro x
      obtain ⟨W,hW,hx,he⟩ := exists_verticalExcess_extension f.holomorphic f.surjective
        D.R D.U D.correction D.e S (fun b ↦ (hr b).mp) (x := x) (D.R.mem_domain (p x))
      refine ⟨W,hW,hx,?_⟩
      filter_upwards [he] with y hy
      exact fun ht ↦ hy (D.correction.ne_zero_of_regular ((hr (p y)).mp ht)))
  refine ⟨V,hV,(finite_singular_fiber_supports f.holomorphic f.surjective S f.dimension).subset
    ?_,he⟩
  intro x hx
  have h : ¬ (p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) :=
    fun hh ↦ hw x hh hx
  exact not_imp.mp h

end ComplexGeometry.IsEllipticFibration.PeriodData
