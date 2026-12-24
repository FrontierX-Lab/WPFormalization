import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeProjective
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointAtlas

/-! Local frames of the actual dual of the first direct image, including at nodal curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

variable {S : Scheme.{0}} {g n : ℕ}

theorem rank_on_chart (F : StableMarkedCurveFamily S g n) {R : Type}
    [CommRing R] [_root_.IsReduced R] [IsNoetherianRing R]
    (u : Spec (CommRingCat.of R) ⟶ S) {ρ : Polynomial ℂ →+* R}
    (f : pullback F.prestable.projection u ⟶ Line ℂ R ρ)
    [IsFinite f] (he : f ≫ toBase ℂ R ρ = pullback.snd F.prestable.projection u) :
    Module.Finite R (H1 F u) ∧ Module.Projective R (H1 F u) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (H1 F u) p = g := by
  have hf : Module.Finite R (H1 F u) := by
    unfold H1
    rw [← he]
    exact finite f
  have hd (p : PrimeSpectrum R) :
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] H1 F u) = g := by
    have ht := fibre f p
    rw [he] at ht
    exact ht.trans (genus_over F u p)
  have hp := projective (H1 F u) g hd
  exact ⟨hf,hp,fun p => (Module.rankAtStalk_eq (M := H1 F u) p).trans (hd p)⟩

theorem local_frames (b : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth b]
    (F : StableMarkedCurveFamily S g n) (hr : 2 < 2 * g + n) (x : S) :
    ∃ (A : CommRingCat.{0}) (v : Spec A ⟶ S),
      IsOpenImmersion v ∧ x ∈ Set.range v ∧ Framed F v := by
  obtain ⟨R,hR,hN,u,hu,⟨p,hp⟩,ρ,f,hf,he⟩ := chart b F hr x
  obtain ⟨h₀,h₁,h₂⟩ := rank_on_chart F u f he
  obtain ⟨a,ha,H⟩ := frame_at F u h₀ h₁ h₂ p
  let v := Spec.algebraMap R (Localization.Away a)
  have hm : p ∈ v.opensRange := by
    rw [show v.opensRange = PrimeSpectrum.basicOpen a from
      Scheme.Hom.opensRange_localizationAway (R := R) a]
    exact ha
  obtain ⟨y,hy⟩ := hm
  exact ⟨_,v ≫ u,inferInstance,⟨y,(congrArg u hy).trans hp⟩,H⟩

open StableReal

private theorem stable : 2 < 2 * 4 + 0 := by decide

/-- The very charts used to compute the unmarked genus-four integrals. -/
theorem genus_four (i : Charts stable) (x : (families stable i).base) :
    ∃ (A : CommRingCat.{0}) (u : Spec A ⟶ (families stable i).base),
      IsOpenImmersion u ∧ x ∈ Set.range u ∧
        ∃ (s : Module.Basis (Fin 4) A (H1 (families stable i).family u))
          (t : Module.Basis (Fin 4) A (E (families stable i).family u)),
          ∀ j k, t j (s k) = if k = j then 1 else 0 := by
  let _ : Smooth (families stable i).ground :=
    SmoothOfRelativeDimension.smooth (WP.dimension 4 0) _
  exact local_frames (families stable i).ground (families stable i).family stable x

end WP.AlgebraicGeometry.MarkedCurves.Hodge
