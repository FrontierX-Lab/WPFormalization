import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCuspUnitPairTransport
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPPhysicalRelabel

/-! On a surface with no nontrivial complete quotient automorphism,
the two single-cusp frames of the existing WP relabeling determine
the same surface map. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Brownian.BC

open WP.V5.CuspOpening WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.QuotientConjugacyProof
open WP.External WP.External.HyperbolicPacking

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc}

/-- For a.e. trivial deck normalizer, the already registered
single-cusp geometry of WP relabeling preserves all actual unit
horocycle pair distances under one family of measurable relabelings. -/
theorem original_wp_unit_pair_relabel_ae_of_trivial_normalizer
    (W : ClassicalWPSource SB) (hRelabel : ClassicalWPPhysicalCuspRelabeling W)
    (n : ℕ) (hs : WP.Stable 0 n) (σ : Equiv.Perm (Fin n))
    (hNormal : ∀ᵐ X ∂wpProbability G 0 n,
      ∀ a : PSL2, (Deck (SB.group 0 n hs X)).map (MulAut.conj a).toMonoidHom =
        Deck (SB.group 0 n hs X) → a ∈ Deck (SB.group 0 n hs X)) :
    ∃ e : G.Moduli 0 n (fun _ => 0) ≃ᵐ G.Moduli 0 n (fun _ => 0),
      MeasurePreserving e (wpProbability G 0 n) (wpProbability G 0 n) ∧
      ∀ᵐ X ∂wpProbability G 0 n,
        let C := (W.typeData 0 n hs).sourceCusps X
        let D := (W.typeData 0 n hs).sourceCusps (e X)
        ∀ i j : Fin n, liftedLabelledUnitProxyDistance C i j =
          liftedLabelledUnitProxyDistance D (σ i) (σ j) := by
  obtain ⟨e,hMP,hGeo⟩ := hRelabel n hs σ
  have hProb : MeasurePreserving e (wpProbability G 0 n) (wpProbability G 0 n) := by
    refine ⟨e.measurable,?_⟩
    unfold wpProbability
    rw [Measure.map_smul _ e.measurable.aemeasurable,hMP.map_eq]
  refine ⟨e,hProb,?_⟩
  filter_upwards [hProb.quasiMeasurePreserving.ae hNormal] with X hX
  let C := (W.typeData 0 n hs).sourceCusps X
  let D := (W.typeData 0 n hs).sourceCusps (e X)
  let Γ := SB.group 0 n hs X
  let Λ := SB.group 0 n hs (e X)
  change ∀ i j : Fin n, liftedLabelledUnitProxyDistance C i j =
    liftedLabelledUnitProxyDistance D (σ i) (σ j)
  intro i j
  obtain ⟨a,hG,hi⟩ := hGeo X i
  obtain ⟨a',hG',hj⟩ := hGeo X j
  let b := a*a'⁻¹
  have hInv : Λ.val.group.map (MulAut.conj a'⁻¹).toMonoidHom = Γ.val.group :=
    conjugate_map_inverse Γ Λ a' hG'
  have hb : b ∈ Deck Λ := by
    apply hX b
    change Λ.val.group.map (MulAut.conj (a*a'⁻¹)).toMonoidHom = Λ.val.group
    rw [←WP.V5.IntrinsicLift.map_conj_comp,hInv,hG]
  let b₁ : Deck Λ := ⟨b,hb⟩
  have hJ₀ : a*(C.peripheral.generator j : PSL2)*a⁻¹ =
      b*(a'*(C.peripheral.generator j : PSL2)*a'⁻¹)*b⁻¹ := by
    dsimp only [b]
    group
  have hI : a*(C.peripheral.generator i : PSL2)*a⁻¹ =
      ((1:Deck Λ):PSL2)*(D.peripheral.generator (σ i) : PSL2)*(((1:Deck Λ):PSL2)⁻¹) ∨
      a*(C.peripheral.generator i : PSL2)*a⁻¹ =
        ((1:Deck Λ):PSL2)*(D.peripheral.generator (σ i) : PSL2)⁻¹*(((1:Deck Λ):PSL2)⁻¹) := by
    simpa only [Subgroup.coe_one,one_mul,inv_one,mul_one] using hi
  have hJ : a*(C.peripheral.generator j : PSL2)*a⁻¹ =
      (b₁:PSL2)*(D.peripheral.generator (σ j) : PSL2)*(b₁:PSL2)⁻¹ ∨
      a*(C.peripheral.generator j : PSL2)*a⁻¹ =
        (b₁:PSL2)*(D.peripheral.generator (σ j) : PSL2)⁻¹*(b₁:PSL2)⁻¹ := by
    rw [hJ₀]
    rcases hj with h | h
    · left
      rw [show a'*(C.peripheral.generator j : PSL2)*a'⁻¹ =
        (D.peripheral.generator (σ j):PSL2) from h]
    · right
      rw [show a'*(C.peripheral.generator j : PSL2)*a'⁻¹ =
        (D.peripheral.generator (σ j):PSL2)⁻¹ from h]
  exact liftedLabelledUnitProxyDistance_conj C D a hG i j (σ i) (σ j) 1 b₁ hI hJ

end WP.V5.Brownian.BC
