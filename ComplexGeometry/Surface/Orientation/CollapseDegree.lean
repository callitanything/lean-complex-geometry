module

public import ComplexGeometry.Manifold.Topology.SphereCollapse
import ComplexGeometry.Surface.Orientation.RegularIndex
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import ComplexGeometry.Manifold.Open.OpenRestriction
import ComplexGeometry.Manifold.Topology.RegularOrientation

/-!
# The degree of the collapse of a coordinate ball

For a complex surface with a holomorphic coordinate `e`, the local index of the collapse of the
coordinate ball at the center is the index of the inverse stereographic coordinate at the origin.
In particular it depends neither on the surface nor on the coordinate.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ComplexGeometry.SphereCollapse
open CategoryTheory TauCeti TopologicalSpace Filter Set Metric Module Singular Topology
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (hF : finrank ℂ F = 2)

local instance realInner : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  (hE : finrank ℂ E = 2) (e : OpenPartialHomeomorph X F)

/-- The inverse stereographic coordinate as a continuous map. -/
def inverseMap [Fact (finrank ℝ (WithLp 2 (F × ℝ)) = 4 + 1)] : C(F, Sphere F) :=
  ⟨inverse, (contMDiff_inverse (n := 4)).continuous⟩

variable [Fact (finrank ℝ (WithLp 2 (F × ℝ)) = 4 + 1)]

/-- The local index of the collapse at the center of the coordinate is the index of the inverse
stereographic coordinate at the origin. -/
private theorem localIndex_collapse
    (o : HomologicalOrientation (Sphere F) (EuclideanSpace ℝ (Fin 4)) 4)
    (f : C(X, Sphere F)) (hf : ⇑f = collapse e)
    (he : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ e e.source)
    (hd : ∀ x ∈ e.source, Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) e x))
    {x : X} (hx : x ∈ e.source) (h₀ : e x = 0) :
    (complexFundamentalOrientation X (r := 1) hE).localIndex o f x =
      (complexFundamentalOrientation F (r := 1) hF).localIndex o inverseMap 0 := by
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  let U : Opens X := ⟨e.source ∩ e ⁻¹' ball 0 1, e.isOpen_inter_preimage isOpen_ball⟩
  have hU (z : X) (hz : z ∈ U) : z ∈ e.source ∧ ‖e z‖ < 1 := ⟨hz.1, by simpa using hz.2⟩
  have hxU : x ∈ U := ⟨hx, by simp [h₀]⟩
  let g : C(U, F) := ⟨fun z ↦ e z.val,
    (e.continuousOn.mono (fun z (hz : z ∈ U) ↦ hz.1)).domRestrict⟩
  have hfg (z : U) : f z.val = inverseMap (g z) := by
    rw [hf]
    exact collapse_of_norm_lt_one e (hU _ z.property).1 (hU _ z.property).2
  have hinj : Function.Injective (inverse (F := F)) :=
    Function.LeftInverse.injective coordinate_inverse
  have hgx : g ⟨x, hxU⟩ = 0 := h₀
  have hy : f x = inverseMap (0 : F) := (hfg ⟨x, hxU⟩).trans (congrArg _ hgx)
  have hu : ∀ z ∈ U, f z = inverseMap (0 : F) → z = x := by
    intro z hz h
    have h' := hinj ((hfg ⟨z, hz⟩).symm.trans h)
    exact e.injOn hz.1 hx (h'.trans h₀.symm)
  rw [HomologicalOrientation.localIndex_eq_iff _ _ hS f hy U.isOpen hxU hu,
    complexOrientation_on_open hE U ⟨x, hxU⟩]
  have hg : g ⁻¹' {g ⟨x, hxU⟩} ⊆ {⟨x, hxU⟩} := by
    intro z hz
    exact Subtype.ext (e.injOn z.property.1 hx hz)
  have hi := isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U ⟨x, hxU⟩
  have hex := he.contMDiffAt (e.open_source.mem_nhds hx)
  have hm := map_complexOrientation_of_regular hE hF g hg
    (hex.comp (f := (Subtype.val : U → X)) (⟨x, hxU⟩ : U) hi.contMDiffAt) (by
      change Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) (e ∘ (Subtype.val : U → X)) ⟨x, hxU⟩)
      rw [mfderiv_comp _ (hex.mdifferentiableAt (by simp))
        (hi.contMDiffAt.mdifferentiableAt (by simp))]
      exact (hd x hx).comp (hi.mfderivToContinuousLinearEquiv (by simp)).bijective)
  have hk : (inverseMap : C(F, Sphere F)) ⁻¹' {inverseMap 0} ⊆ {0} := fun z hz ↦ hinj hz
  have h₁ := (HomologicalOrientation.localIndex_eq_iff_of_preimage_subset
    (complexFundamentalOrientation F (r := 1) hF) o hS inverseMap (x := 0) rfl hk).mp rfl
  have hg₀ : g ⁻¹' {(0 : F)} ⊆ {⟨x, hxU⟩} := by rwa [← hgx]
  have hm' : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g (S := {⟨x, hxU⟩}) (T := {0}) hg₀ 4
      (complexFundamentalOrientation U (r := 1) hE ⟨x, hxU⟩).val =
        (complexFundamentalOrientation F (r := 1) hF 0).val := by
    revert hg₀
    rw [← hgx]
    exact fun _ ↦ hm
  have hc : f.restrict (U : Set X) = inverseMap.comp g := ContinuousMap.ext hfg
  rw [← h₁, ← hm', ← ConcreteCategory.comp_apply, localHomologyMap_comp]
  simp only [hc]
  rfl

/-- The image of the fundamental class under the collapse depends neither on the surface nor on
the coordinate. -/
theorem mapFundamentalClass_collapse [CompactSpace X] [ConnectedSpace (Sphere F)]
    (o : HomologicalOrientation (Sphere F) (EuclideanSpace ℝ (Fin 4)) 4)
    (f : C(X, Sphere F)) (hf : ⇑f = collapse e)
    (he : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ e e.source)
    (hd : ∀ x ∈ e.source, Function.Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) e x))
    {x : X} (hx : x ∈ e.source) (h₀ : e x = 0) :
    (complexFundamentalOrientation X (r := 1) hE).mapFundamentalClass
        (real_dimension_of_complex (r := 1) hE) f =
      (complexFundamentalOrientation F (r := 1) hF).localIndex o inverseMap 0 •
        o.fundamentalClass (by simp) := by
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  have hfib : f ⁻¹' {inverseMap 0} = {x} := by
    ext z
    constructor
    · intro hz
      have hz' : collapse e z = inverse 0 := (congrFun hf z).symm.trans hz
      have hn := mem_of_collapse_snd_neg e (x := z) (by
        rw [hz']
        exact inverse_snd_neg (by simp))
      have hi := (collapse_of_norm_lt_one e hn.1 hn.2).symm.trans hz'
      have hi' := Function.LeftInverse.injective coordinate_inverse hi
      exact e.injOn hn.1 hx (hi'.trans h₀.symm)
    · rintro rfl
      change f z = inverse 0
      rw [hf, collapse_of_norm_lt_one e hx (by simp [h₀]), h₀]
  rw [HomologicalOrientation.mapFundamentalClass_eq_degree_smul _ o _ hS,
    ← HomologicalOrientation.localDegree_eq_degree _ o _ hS f.continuous.isProperMap
      (inverseMap 0),
    HomologicalOrientation.localDegree_eq_localIndex _ o _ hS f hfib,
    localIndex_collapse hF hE e o f hf he hd hx h₀]

end ComplexGeometry.SphereCollapse
