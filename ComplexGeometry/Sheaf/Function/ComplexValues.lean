module

public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative
public import ComplexGeometry.Topology.Connectedness.LocalImaginaryMinimum
public import ANNS.ChapterII.CechLerayComparison
public import ANNS.ChapterII.TopologicalComparisonCochains

/-!
# Complex-valued evaluation on an additive sheaf
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

variable {X : TopCat.{0}} {F : AbSheaf X}
  {G : Type} [AddCommGroup G] {ι : Type} {U : ι → Opens X}

/-- This evaluation need not be faithful. In particular, the argument
allows a sheaf with nilpotents. -/
structure ComplexValues (F : AbSheaf X) where
  eval : ∀ V : Opens X, S F.obj V →+ (V → ℂ)
  restrict : ∀ {V W : Opens X} (e : V ≤ W) (s : S F.obj W) (x : V),
    eval V (res F.obj e s) x = eval W s ⟨x.val, e x.property⟩
  continuous : ∀ V s, Continuous (eval V s)
  minimum : ∀ V s, ConstantAtImaginaryMin (eval V s)

namespace ComplexValues

variable (L : ComplexValues F)

def Extends (φ : GX X G ⟶ F) (k : G →+ ℂ) : Prop :=
  ∀ (V : Opens X) (s : S (GX X G).obj V) (x : V),
    L.eval V (φ.hom.app (op V) s) x = k (s.val x)

def primitive (u : A F U 0) (i : ι) : U i → ℂ :=
  L.eval (U i) (point F.obj U u i le_rfl)

theorem primitive_eq (u : A F U 0) {V : Opens X}
    (i : ι) (e : V ≤ U i) (x : V) :
    L.eval V (point F.obj U u i e) x =
      L.primitive u i ⟨x.val, e x.property⟩ := by
  change L.eval V (point F.obj U u i e) x =
    L.eval (U i) (point F.obj U u i le_rfl) ⟨x.val, e x.property⟩
  rw [← L.restrict e (point F.obj U u i le_rfl) x]
  have hp : res F.obj e (point F.obj U u i le_rfl) = point F.obj U u i e := by
    unfold point part
    exact res_res F.obj e _ _
  rw [hp]

end ComplexValues

end ComplexGeometry
