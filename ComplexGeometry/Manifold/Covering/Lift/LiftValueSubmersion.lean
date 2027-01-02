module
import ComplexGeometry.Manifold.Open.OpenDifferential
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLiftGerms
public import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
import ComplexGeometry.Manifold.Open.OpenExtension

/-! # Submersive evaluation of holomorphic lift germs -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  (p : X → B) (q : D → B)
  (hπ : IsCoveringMap (holomorphicLiftBase E p q))

omit [IsManifold 𝓘(ℂ) ∞ D] in
/-- A regular local representative gives a submersive evaluation map. -/
theorem holomorphicLiftValue_surjective_of_germ
    (y : HolomorphicLiftSpace E p q) (U : Opens X) (hy : y.base ∈ U)
    (s : (holomorphicLiftSheaf E p q).presheaf.obj (op U))
    (hs : (holomorphicLiftSheaf E p q).presheaf.germ U y.base hy s = y.germ)
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) s.val ⟨y.base,hy⟩)) :
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) :=
      isManifold_liftAtlas hπ.isLocalHomeomorph
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (holomorphicLiftValue E p q) y) := by
  let : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
  have hbase : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (holomorphicLiftBase E p q) y :=
    isLocalDiffeomorph_liftAtlas hπ.isLocalHomeomorph y
  have hsm : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ s.val := s.property.1
  obtain ⟨f,hf,hfx⟩ := exists_contMDiffAt_open_extension U s.val hsm y.base hy
  have he : f ∘ (Subtype.val : U → X) = s.val := funext hf
  have hcomp := mfderiv_comp (⟨y.base,hy⟩ : U) (hfx.mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (I := 𝓘(ℂ,E)) (U := U) (n := ∞) _).mdifferentiableAt (by simp))
  have hfsurj : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f y.base) := by
    rw [he] at hcomp
    have hsub := modelDifferential_openVal (E := E) U (⟨y.base,hy⟩ : U)
    intro v
    obtain ⟨w,hw⟩ := hd v
    refine ⟨w,?_⟩
    have hh := congrArg (fun A => A w) hcomp
    change modelDifferential E ℂ s.val ⟨y.base,hy⟩ w =
      modelDifferential E ℂ f y.base (modelDifferential E E (Subtype.val : U → X) ⟨y.base,hy⟩ w) at hh
    rw [hsub] at hh
    exact hh.symm.trans hw
  have hevent : holomorphicLiftValue E p q =ᶠ[𝓝 y] f ∘ holomorphicLiftBase E p q := by
    filter_upwards [y.eventually_nhds hy s hs] with z ⟨hz,hz'⟩
    change holomorphicLiftValue E p q z = f z.base
    rw [holomorphicLiftValue, hz', TopCat.stalkToFiber_germ]
    exact (hf ⟨z.base,hz⟩).symm
  have hder := hevent.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))
  have hsurj : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (f ∘ holomorphicLiftBase E p q) y) := by
    have hchain : mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (f ∘ holomorphicLiftBase E p q) y =
        (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f y.base).comp
          (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (holomorphicLiftBase E p q) y) :=
      mfderiv_comp y (hfx.mdifferentiableAt (by simp)) (hbase.contMDiffAt.mdifferentiableAt (by simp))
    rw [hchain]
    exact hfsurj.comp ((hbase.mfderivToContinuousLinearEquiv (by simp)).surjective)
  rw [hder]
  exact (tangentSpaceCast 𝓘(ℂ) ((f ∘ holomorphicLiftBase E p q) y)
    (holomorphicLiftValue E p q y)).surjective.comp hsurj
end ComplexGeometry
