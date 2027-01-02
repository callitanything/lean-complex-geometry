module

public import ComplexGeometry.Topology.Winding.Basic
import ComplexGeometry.Topology.Homology.Singular.LocalCochain
public import ANNS.ChapterII.SingularEdgeUnion
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices

/-!
# The winding cochain and its local coboundary

Use an arbitrary total function that is continuous on the patch of
interest. On each edge in the punctured patch the cochain is the increment
of a lifted logarithm. Its differential vanishes on the punctured patch.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open unitInterval
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.Singular.Winding

variable {X : Type} [TopologicalSpace X] {D V : Set X} (f : X → ℂ)

/-- Winding increment, with an arbitrary extension outside the patch. -/
def cochain : Integral.SimplicialCochains.Cochain (singularSet X) ℤ 1 :=
  fun s ↦ turn (f ∘ edgeEquiv X s)

theorem cochain_eq {s : (singularSet X) _⦋1⦌} {g : X → ℂ} (hc : ContinuousOn g D)
    (he : ∀ x ∈ D, (ANNS.LineClass.Exp (g x)).val = f x) (hs : ∀ y, s.down.hom y ∈ D) :
    cochain f s = sheet (f (edgeEquiv X s 1)) (g (edgeEquiv X s 1)) -
      sheet (f (edgeEquiv X s 0)) (g (edgeEquiv X s 0)) := by
  have hm (t : I) : edgeEquiv X s t ∈ D := hs _
  have hcont : Continuous (g ∘ edgeEquiv X s) :=
    hc.comp_continuous (edgeEquiv X s).continuous hm
  exact turn_eq hcont (fun t ↦ he _ (hm t))

theorem closedOn (hc : ContinuousOn f D) (hn : ∀ x ∈ D, f x ≠ 0)
    (s : (singularSet X) _⦋2⦌) (hs : ∀ y, s.down.hom y ∈ D) :
    Integral.SimplicialCochains.differential (singularSet X) ℤ 1 (cochain f) s = 0 := by
  have hm (t : Triangle) : triangleEquiv X s t ∈ D := hs _
  let u : C(Triangle, ℂ) := ⟨f ∘ triangleEquiv X s,
    hc.comp_continuous (triangleEquiv X s).continuous hm⟩
  have hne (t : Triangle) : u t ≠ 0 := hn _ (hm t)
  have h := turn_triangle u hne
  rw [Integral.SimplicialCochains.differential_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_smul, neg_one_smul, even_two, Even.neg_one_pow]
  change turn (f ∘ edgeEquiv X ((singularSet X).δ 0 s)) -
    turn (f ∘ edgeEquiv X ((singularSet X).δ 1 s)) +
    turn (f ∘ edgeEquiv X ((singularSet X).δ 2 s)) = 0
  have he (i : Fin 3) : f ∘ edgeEquiv X ((singularSet X).δ i s) = face i u := by
    rw [edgeEquiv_face]
    rfl
  rw [he 0, he 1, he 2]
  exact h

theorem exists_cocycle (hD : IsOpen D) (hV : IsOpen V) (hu : D ∪ V = Set.univ)
    (hc : ContinuousOn f D) (hn : ∀ x ∈ D ∩ V, f x ≠ 0) :
    ∃ c : SC (G := ℤ) (singularSet X) 2,
      (∀ s : (singularSet X) _⦋2⦌, (∀ y, s.down.hom y ∈ D) →
        c.val s = Integral.SimplicialCochains.differential (singularSet X) ℤ 1 (cochain f) s) ∧
      (∀ s : (singularSet X) _⦋2⦌, (∀ y, s.down.hom y ∈ V) → c.val s = 0) := by
  apply exists_local_cocycle hD hV hu 1 (cochain f)
  intro s hs
  apply closedOn f (hc.mono Set.inter_subset_left) hn s hs

end ComplexGeometry.Singular.Winding
