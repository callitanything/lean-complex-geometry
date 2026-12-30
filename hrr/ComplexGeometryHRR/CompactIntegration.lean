module

public import ComplexGeometryHRR.PairSupport
public import ComplexGeometryHRR.GeneratorPair
public import ComplexGeometryHRR.KroneckerPair
public import AtiyahSinger.Topology.CompactManifoldPairing
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AtiyahSinger

namespace IndexInterop

noncomputable section

variable {M E : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  [CompactSpace M] (o : TauCeti.HomologicalOrientation M E n) (hn : Module.finrank ℝ E = n)

/-- On a compact base one class supplies all the local compatibility witnesses. -/
def asOrientation : AtiyahSinger.HomologicalOrientation n M where
  localGenerator := asGenerator o hn
  locally_compatible := by
    intro x
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, toPair ℤ n Set.univᶜ (o.fundamentalClass hn), ?_⟩
    intro y hy
    exact (ConcreteCategory.congr_hom (toPair_inclusion ℤ n Set.univᶜ {y}ᶜ
      (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy))) (o.fundamentalClass hn)).trans
        (global_projects o hn y)

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M]

theorem compact_projection (K : Compacts M) :
    compactRelativeFundamentalClass (asOrientation o hn) K =
      toPair ℤ n ((K : Set M)ᶜ) (o.fundamentalClass hn) := by
  apply (existsUnique_compactRelativeFundamentalClass (asOrientation o hn) K).unique
  · exact compactRelativeFundamentalClass_restriction _ _
  intro x hx
  exact (ConcreteCategory.congr_hom (toPair_inclusion ℤ n ((K : Set M)ᶜ) {x}ᶜ
    (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))) (o.fundamentalClass hn)).trans
      (global_projects o hn x)

theorem compact_projection_rat (K : Compacts M) :
    rationalCompactRelativeFundamentalClass (asOrientation o hn) K =
      toPair ℚ n ((K : Set M)ᶜ) (singularHomologyRationalization M n (o.fundamentalClass hn)) := by
  unfold rationalCompactRelativeFundamentalClass
  rw [compact_projection]
  exact ConcreteCategory.congr_hom (toPair_rational n ((K : Set M)ᶜ)) (o.fundamentalClass hn)

theorem support_pairing (a : compactSupportCohomology ℚ M n) :
    compactSupportCohomologyIntegral (asOrientation o hn) a =
      pairing ℚ n (compactSupportCohomologyToOrdinary ℚ M n a)
        (singularHomologyRationalization M n (o.fundamentalClass hn)) := by
  obtain ⟨K, b, rfl⟩ := compactSupportCohomology_exists_representative ℚ M n a
  rw [compactSupportCohomologyIntegral_eq_duality_augmentation,
    compactPoincareDuality_representative]
  change ((TopCat.of M).singularHomology₀ε (singularCoefficient ℚ)
    (relativeSingularCapProduct ℚ ((K : Set M)ᶜ) n 0 b
      (rationalCompactRelativeFundamentalClass (asOrientation o hn) K))).down = _
  rw [compact_projection_rat]
  exact pairing_support ℚ K b _

theorem integral_pairing (a : singularCohomology ℚ M n) :
    compactManifoldCohomologyIntegral (asOrientation o hn) a =
      pairing ℚ n a (singularHomologyRationalization M n (o.fundamentalClass hn)) := by
  refine (support_pairing o hn ((compactSupportCohomologyIso ℚ M n).inv a)).trans ?_
  exact congrArg (fun z : singularCohomology ℚ M n ↦
    pairing ℚ n z (singularHomologyRationalization M n (o.fundamentalClass hn)))
    (Iso.inv_hom_id_apply (compactSupportCohomologyIso ℚ M n) a)

theorem integral_int (a : singularCohomology ℤ M n) :
    compactManifoldCohomologyIntegral (asOrientation o hn) (singularCohomologyRationalization M n a) =
      ((o.evalFundamentalClass hn (singularCoefficient ℤ) (ContinuousMap.id M) a).down : ℚ) := by
  exact (integral_pairing o hn (singularCohomologyRationalization M n a)).trans
    ((pairing_rational n a (o.fundamentalClass hn)).trans
      (congrArg (fun z : ℤ ↦ (z : ℚ)) (pairing_fundamental o hn a)))


end
end IndexInterop
