module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCech
import ComplexGeometry.LineBundle.Pullback.PullbackOpen
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Restricting local primitives to the normalization
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The local primitives of a positive power glue after restriction to a
normalization of the zero set. -/
theorem IsReducedSection.exists_glued_normal_primitive
    (hr : F.IsReducedSection s S) (Y : CompactNormalization E S)
    (n : ℕ) (hn : 0 < n) (U : X → Opens X) (hU : ∀ x, x ∈ U x)
    (z : A (GX (TopCat.of X) ℤ) U 1)
    (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) :
    ∃ t : ((F.power n).pullback Y.holomorphic).sections,
      ∀ (i : X) (y : Y.Source) (hy : Y.map y ∈ U i),
        t.val y = (show (F.power n).sectionsOn (U i) from
          point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl).val ⟨Y.map y,hy⟩ := by
  let K := F.power n
  let G := additiveSheaf K.moduleSheaf
  let t (i : X) : K.sectionsOn (U i) := point G.obj U c i le_rfl
  let g (y : Y.Source) : ℂ := (t (Y.map y)).val ⟨Y.map y,hU (Y.map y)⟩
  have hlocal (i : X) (y : Y.Source) (hy : Y.map y ∈ U i) :
      g y = (t i).val ⟨Y.map y,hy⟩ := by
    let x : (U (Y.map y) ⊓ U i : Opens X) := ⟨Y.map y,hU (Y.map y),hy⟩
    have hh := F.integralPower_primitive_sub s n U z c hc (Y.map y) i x
    change (t i).val ⟨Y.map y,hy⟩ - g y = _ at hh
    rw [(hr.eq_zero_iff (Y.map y)).mpr (Y.mem y), zero_pow hn.ne', mul_zero] at hh
    exact (sub_eq_zero.mp hh).symm
  have hg : g ∈ (K.pullback Y.holomorphic).sections := by
    apply (K.pullback Y.holomorphic).mem_sections_of_locally
    intro y
    let V := fiberTube Y.holomorphic.continuous (U (Y.map y))
    have hy : y ∈ V := hU (Y.map y)
    refine ⟨V,hy,?_⟩
    have he : g ∘ (Subtype.val : V → Y.Source) =
        (K.pullbackOn Y.holomorphic (U (Y.map y)) (t (Y.map y))).val := by
      funext w
      exact hlocal (Y.map y) w.val w.property
    rw [he]
    exact (K.pullbackOn Y.holomorphic (U (Y.map y)) (t (Y.map y))).property
  exact ⟨⟨g,hg⟩,hlocal⟩

end ComplexGeometry.LineCocycle
