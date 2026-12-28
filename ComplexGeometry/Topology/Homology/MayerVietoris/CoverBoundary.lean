module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# The rational Mayer–Vietoris boundary for two open sets
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open CategoryTheory AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U V : Set X}
  (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)

namespace RationalHomology

/-- The boundary of the Mayer–Vietoris sequence in degree one. -/
def coverBoundary : RationalHomology X 1 →ₗ[ℚ] RationalHomology ↥(U ∩ V) 0 :=
  (TopCat.mayerVietorisδ (X := TopCat.of X) (ModuleCat.of ℚ ℚ) hU hV hc 1 0).hom

theorem coverBoundary_naturality {A B : Set Y} (ha : IsOpen A) (hb : IsOpen B)
    (hd : A ∪ B = univ) (p : C(X, Y)) (hu : MapsTo p U A) (hv : MapsTo p V B)
    (z : RationalHomology X 1) :
    coverBoundary ha hb hd (map p 1 z) =
      map (⟨(hu.inter_inter hv).restrict, p.continuous.restrict (hu.inter_inter hv)⟩ :
        C(↥(U ∩ V), ↥(A ∩ B))) 0 (coverBoundary hU hV hc z) := by
  have hh := ConcreteCategory.congr_hom
    (TopCat.mayerVietorisδ_naturality (ModuleCat.of ℚ ℚ) hU hV hc ha hb hd
      (TopCat.ofHom p) hu hv 1 0) z
  change map (⟨(hu.inter_inter hv).restrict, p.continuous.restrict (hu.inter_inter hv)⟩ :
      C(↥(U ∩ V), ↥(A ∩ B))) 0 (coverBoundary hU hV hc z) =
    coverBoundary ha hb hd (map p 1 z) at hh
  exact hh.symm

end RationalHomology

end ComplexGeometry
