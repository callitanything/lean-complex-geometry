module

public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
import ComplexGeometry.Manifold.Chart.CoordinateBall
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# Čech representatives of rational classes on a complex manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open ANNS.Integral.SimplicialCochains Singular Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type} {U : ι → Opens X}

variable (E) in
/-- Holomorphic image of a rational Čech cocycle of degree one. -/
abbrev rationalCechClass (hU : iSup U = ⊤) (x : A (GX (TopCat.of X) ℚ) U 1) (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) :
    holomorphicCohomology E X 1 :=
  constantHolomorphicClass E X (Rat.castHom ℂ).toAddMonoidHom 1
    (kappa (GX (TopCat.of X) ℚ) 1 hU (cl x hx))

theorem exists_contractible_coordinate_cover (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) ∞ X] :
    ∃ U : X → Opens X, iSup U = ⊤ ∧ ∀ i, ContractibleSpace ↥(U i) := by
  have h (x : X) : ∃ U : Opens X, x ∈ U ∧ ContractibleSpace ↥U := by
    obtain ⟨U,V,hx,_,hc,⟨e⟩⟩ := exists_convex_coordinates E (W := ⊤) (b := x) trivial
    let : ContractibleSpace ↥V := hc.contractibleSpace ⟨_,(e ⟨x,hx⟩).property⟩
    exact ⟨U,hx,e.toHomeomorph.contractibleSpace⟩
  choose U hx hU using h
  exact ⟨U, top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hx x⟩),hU⟩

variable [T2Space X] [ParacompactSpace X]

theorem rationalCechClass_eq_neg (hU : iSup U = ⊤)
    (x : A (GX (TopCat.of X) ℚ) U 1) (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0)
    (a : SC (G := ℚ) (singularSet X) 1)
    (h : toSingular hU ℚ 1 (cl x hx) = -ordinaryClass (TopCat.of X) ℚ 1 a) :
    rationalCechClass E hU x hx =
      -singularToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom 1
        (ordinaryClass (TopCat.of X) ℚ 1 a) := by
  have he := singularToHolomorphic_cover E X (Rat.castHom ℂ).toAddMonoidHom hU (cl x hx)
  rw [h,map_neg] at he
  exact he.symm

end ComplexGeometry
