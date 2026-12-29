module

public import ComplexGeometry.Topology.Cohomology.Cech.AreaPrimitive
public import ComplexGeometry.Topology.Cohomology.Cech.EdgeConstancy

/-!
# Area corrections on double and triple intersections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial ComplexConjugate

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]

theorem isLocallyConstant_area_difference {U V W : Opens X} (hU : W ≤ U) (hV : W ≤ V)
    {a : Cochain (singularSet X) ℂ 1} {w : Cochain (singularSet X) ℝ 1}
    {f g : X → ℂ} {l m : X → ℝ}
    (hf : IsEdgePrimitiveOn U a f) (hg : IsEdgePrimitiveOn V a g)
    (hl : IsEdgePrimitiveOn U (fun s ↦ w s - (a s * conj (f (edgeEquiv X s 0))).im) l)
    (hm : IsEdgePrimitiveOn V (fun s ↦ w s - (a s * conj (g (edgeEquiv X s 0))).im) m) :
    IsLocallyConstant (fun x : W ↦ l x - m x - (g x * conj (g x - f x)).im) := by
  apply isLocallyConstant_of_edges (U := W) (fun x ↦ l x - m x - (g x * conj (g x - f x)).im)
  intro s hs
  have hu : ∀ y, s.down.hom y ∈ U := fun t ↦ hU (hs t)
  have hv : ∀ y, s.down.hom y ∈ V := fun t ↦ hV (hs t)
  rw [sub_eq_iff_eq_add.mp (hf s hu), sub_eq_iff_eq_add.mp (hg s hv),
    sub_eq_iff_eq_add.mp (hl s hu), sub_eq_iff_eq_add.mp (hm s hv)]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im]
  ring

theorem area_difference_add {ι : Type} (f : ι → ℂ) (l : ι → ℝ) (i j k : ι) :
    (l i - l j - (f j * conj (f j - f i)).im) +
    (l j - l k - (f k * conj (f k - f j)).im) -
    (l i - l k - (f k * conj (f k - f i)).im) =
      ((f k - f j) * conj (f j - f i)).im := by
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

end ComplexGeometry.Singular
