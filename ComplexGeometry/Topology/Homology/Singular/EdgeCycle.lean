module

public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import ComplexGeometry.Topology.Homology.Singular.RealCoefficients

/-!
# The cycle of one closed edge and real coefficients

An edge with equal faces is a cycle with coefficient one. Its class agrees
with the Hurewicz class of the loop, and extension of the coefficients from
the integers to the real numbers preserves the edge.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Simplicial AlgebraicTopology HomologicalComplex Function
open scoped MonoidalCategory

namespace ComplexGeometry.Singular

universe u v w

section Edge

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]
  {S T : SSet.{w}} (R : C) (s : S _⦋1⦌) (h : S.δ 0 s = S.δ 1 s)

include h in
theorem edge_comp_d : S.ιChainComplex (R := R) s ≫ (S.chainComplex R).d 1 0 = 0 := by
  rw [S.ιChainComplex_d,Fin.sum_univ_two,h]
  simp

/-- An edge with equal faces, as a cycle on the coefficient object. -/
def edgeCycle : R ⟶ (S.chainComplex R).cycles 1 :=
  (S.chainComplex R).liftCycles (S.ιChainComplex s) 0
    ((ComplexShape.down ℕ).next_eq' (by decide)) (edge_comp_d R s h)

@[reassoc (attr := simp)]
theorem edgeCycle_iCycles : edgeCycle R s h ≫ (S.chainComplex R).iCycles 1 = S.ιChainComplex s :=
  (S.chainComplex R).liftCycles_i _ _ _ _

theorem edgeCycle_naturality (f : S ⟶ T) (h' : T.δ 0 (f.app _ s) = T.δ 1 (f.app _ s)) :
    edgeCycle R s h ≫ cyclesMap (SSet.chainComplexMap f R) 1 = edgeCycle R (f.app _ s) h' := by
  apply (cancel_mono ((T.chainComplex R).iCycles 1)).mp
  rw [Category.assoc,cyclesMap_i,edgeCycle_iCycles_assoc,SSet.ι_chainComplexMap_f,edgeCycle_iCycles]

end Edge

variable {X : Type} [TopologicalSpace X]

theorem realHomologyMap_edgeCycle (s : (singularSet X) _⦋1⦌)
    (h : (singularSet X).δ 0 s = (singularSet X).δ 1 s) :
    realHomologyMap X 1 ((chains X).homologyπ 1 (edgeCycle integerCoefficients.{0} s h (ULift.up 1))) =
      ((singularSet X).chainComplex (ModuleCat.of ℝ ℝ)).homologyπ 1
        (edgeCycle (ModuleCat.of ℝ ℝ) s h (1 : ℝ)) := by
  let F := ModuleCat.restrictScalars (Int.castRingHom ℝ)
  let K := (singularSet X).chainComplex (𝟙_ (ModuleCat.{0} ℝ))
  let ρ := (TopCat.of X).restrictScalarsChainMap (Int.castRingHom ℝ) realUnit
  have hc : edgeCycle integerCoefficients.{0} s h ≫ cyclesMap ρ 1 ≫ ((K.sc 1).mapCyclesIso F).hom =
      realUnit ≫ F.map (edgeCycle (𝟙_ (ModuleCat.{0} ℝ)) s h) := by
    apply (cancel_mono (F.map (K.iCycles 1))).mp
    simp only [Category.assoc]
    erw [ShortComplex.mapCyclesIso_hom_iCycles]
    erw [cyclesMap_i]
    rw [edgeCycle_iCycles_assoc,← F.map_comp,edgeCycle_iCycles]
    exact (TopCat.of X).ιChainComplex_restrictScalarsChainMap_f (Int.castRingHom ℝ) realUnit s
  have hh := (TopCat.of X).homologyπ_restrictScalarsHomologyMap (Int.castRingHom ℝ) realUnit 1
  have hz := ConcreteCategory.congr_hom hh (edgeCycle integerCoefficients.{0} s h (ULift.up 1))
  have hw := ConcreteCategory.congr_hom hc (ULift.up 1)
  refine hz.trans (congrArg (K.homologyπ 1).hom (hw.trans ?_))
  exact congrArg (edgeCycle (𝟙_ (ModuleCat.{0} ℝ)) s h).hom realUnit_one

/-- The class of a loop is the class of its edge with coefficient one. -/
theorem homologyπ_edgeCycle_loop {x : X} (γ : Path x x)
    (h : (singularSet X).δ 0 ((edgeEquiv X).symm γ.toContinuousMap) =
      (singularSet X).δ 1 ((edgeEquiv X).symm γ.toContinuousMap)) :
    (chains X).homologyπ 1 (edgeCycle integerCoefficients.{0} _ h (ULift.up 1)) =
      (hurewicz x (.of (.mk γ))).toAdd := by
  apply (firstHomologyEquivCycles X).injective
  apply Subtype.ext
  rw [firstHomologyEquivCycles_homologyπ,hurewicz_edge]
  have hi : (chains X).iCycles 1 (edgeCycle integerCoefficients.{0} _ h (ULift.up 1)) =
      simplexGenerator.{0,0} (singularSet X) ((edgeEquiv X).symm γ.toContinuousMap) :=
    ConcreteCategory.congr_hom (edgeCycle_iCycles integerCoefficients.{0} _ h) (ULift.up 1)
  rw [hi,project_generator,Equiv.apply_symm_apply]
  rfl

theorem edge_faces_eq (u : C(unitInterval, X)) (h : u 0 = u 1) :
    (singularSet X).δ 0 ((edgeEquiv X).symm u) = (singularSet X).δ 1 ((edgeEquiv X).symm u) := by
  apply (vertexEquiv X).injective
  rw [vertexEquiv_face_zero,vertexEquiv_face_one,Equiv.apply_symm_apply,h]

end ComplexGeometry.Singular
