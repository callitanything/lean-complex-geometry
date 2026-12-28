module

public import ComplexGeometry.Topology.Winding.Cochain
public import ComplexGeometry.Topology.Cohomology.Evaluation.RelativeEvaluation
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The winding homomorphism on integral first homology

Use the same edge parametrization for evaluation and the Hurewicz map.
For a loop presented as two arcs the two sheet increments add directly.
-/

@[expose] public noncomputable section

open CategoryTheory ANNS ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open scoped Simplicial Classical

namespace ComplexGeometry.Singular.Winding

open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0)

/-- Integral cocycle of a continuous nonvanishing function. -/
def cocycle (h : ∀ x, f x ≠ 0) : SC (G := ℤ) (singularSet X) 1 :=
  ⟨cochain f, by
    change differential (singularSet X) ℤ 1 (cochain f) = 0
    funext s
    exact closedOn f f.continuous.continuousOn (fun x _ ↦ h x) s (fun _ ↦ Set.mem_univ _)⟩

/-- Winding number as a homomorphism on integral first homology. -/
def periods (h : ∀ x, f x ≠ 0) : FirstHomology X →ₗ[ℤ] ℤ :=
  simplicialEval (cocycle f h)

theorem periods_map (g : C(Y, X)) (u : FirstHomology Y) :
    periods f hf (FirstHomology.map g u) =
      periods (f.comp g) (fun y ↦ hf (g y)) u := by
  let v := TopCat.toSSet.map (TopCat.ofHom g)
  have he : restrict v 1 (cocycle f hf) = cocycle (f.comp g) (fun y ↦ hf (g y)) := by
    apply Subtype.ext
    funext s
    change turn (f ∘ edgeEquiv X (v.app _ s)) = turn (f.comp g ∘ edgeEquiv Y s)
    congr 1
  change chainEval (functional (cocycle f hf)) (functional_closed (cocycle f hf))
      (HomologicalComplex.homologyMap (SSet.chainComplexMap v integerCoefficients) 1 u) =
    chainEval (functional (cocycle (f.comp g) (fun y ↦ hf (g y))))
      (functional_closed (cocycle (f.comp g) (fun y ↦ hf (g y)))) u
  rw [← he]
  exact chainEval_map (SSet.chainComplexMap v integerCoefficients) _ _ _ _
    (functional_restrict v (cocycle f hf)) u

theorem periods_hurewicz {x : X} (p : Path x x) :
    periods f hf (hurewicz x (.of (.mk p))).toAdd = turn (f ∘ p) := by
  let s := (edgeEquiv X).symm p.toContinuousMap
  let v := simplexGenerator (singularSet X) s
  have hd : (chains X).d 1 0 v = 0 := by
    apply (coordinates (vertexEquiv X)).injective
    rw [map_zero, simplexGenerator_one_boundary]
    simp [s]
  let a := (chains X).moduleCatCyclesMk v 0 (ChainComplex.next_nat_succ 0) hd
  have ha : (hurewicz x (.of (.mk p))).toAdd = (chains X).homologyπ 1 a := by
    apply (firstHomologyEquivCycles X).injective
    apply Subtype.ext
    rw [hurewicz_edge, firstHomologyEquivCycles_homologyπ,
      HomologicalComplex.iCycles_moduleCatCyclesMk, project_generator]
    simp [s]
    rfl
  rw [ha]
  change chainEval (functional (cocycle f hf)) (functional_closed (cocycle f hf))
    ((chains X).homologyπ 1 a) = _
  rw [chainEval_homologyπ, HomologicalComplex.iCycles_moduleCatCyclesMk]
  change (functionEquiv (singularSet X) ℤ 1).symm (cochain f) (simplexGenerator (singularSet X) s) = _
  change (functionEquiv (singularSet X) ℤ 1).symm (cochain f)
    (((singularSet X).ιChainComplex (R := integerCoefficients) s).hom (ULift.up 1)) = _
  rw [functionEquiv_symm_generator]
  simp [cochain, s]

theorem periods_hurewicz_trans {x y : X} (p : Path x y) (q : Path y x) :
    periods f hf (hurewicz x (.of (.mk (p.trans q)))).toAdd =
      turn (f ∘ p) + turn (f ∘ q) := by
  let sp := (edgeEquiv X).symm p.toContinuousMap
  let sq := (edgeEquiv X).symm q.toContinuousMap
  let vp := simplexGenerator (singularSet X) sp
  let vq := simplexGenerator (singularSet X) sq
  have hd : (chains X).d 1 0 (vp + vq) = 0 := by
    apply (coordinates (vertexEquiv X)).injective
    rw [map_zero, map_add, map_add, simplexGenerator_one_boundary, simplexGenerator_one_boundary]
    simp [sp, sq]
  let a := (chains X).moduleCatCyclesMk (vp + vq) 0 (ChainComplex.next_nat_succ 0) hd
  have ha : (hurewicz x (.of (.mk (p.trans q)))).toAdd = (chains X).homologyπ 1 a := by
    apply (firstHomologyEquivCycles X).injective
    apply Subtype.ext
    rw [hurewicz_edge, firstHomologyEquivCycles_homologyπ,
      HomologicalComplex.iCycles_moduleCatCyclesMk, map_add, project_generator, project_generator]
    change pathEdge (.mk (p.trans q)) = _
    rw [Path.Homotopic.Quotient.mk_trans, pathEdge_trans, pathEdge_mk, pathEdge_mk]
    simp [sp, sq]
  rw [ha]
  change chainEval (functional (cocycle f hf)) (functional_closed (cocycle f hf))
    ((chains X).homologyπ 1 a) = _
  rw [chainEval_homologyπ, HomologicalComplex.iCycles_moduleCatCyclesMk, map_add]
  have hg (s : (singularSet X) _⦋1⦌) : functional (cocycle f hf) (simplexGenerator (singularSet X) s) =
      cochain f s := by
    change (functionEquiv (singularSet X) ℤ 1).symm (cochain f)
      (((singularSet X).ιChainComplex (R := integerCoefficients) s).hom (ULift.up 1)) = _
    exact functionEquiv_symm_generator _ _ _ _ _
  rw [hg, hg]
  simp [cochain, sp, sq]

end ComplexGeometry.Singular.Winding
