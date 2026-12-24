import Papers.WP.Proof.Local.GenuineCutModuli.ActualPositivePhysicalDisintegration
import Papers.WP.Proof.Local.GenuineCutModuli.ActualMeasuredCutSubgroupUnfolding
import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitCount

/-! Identify the original one-curve word sum with the actual coset enumeration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.Statements
open Set Function MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (M : GeometricMarkingGroup P) (b : Deck R.val)
local notation "K" => MappingClass P M
local notation "H" => referenceOrderedTupleStabilizer M (fun _ : Fin 1 => b)
local notation "p" => mappingClassOf P M

theorem exists_singleton_coset_word_equiv :
    ∃ e : (K ⧸ H) ≃ ReferenceWordOrbit M b, ∀ c : K ⧸ H,
      (e c).val = (c.out • referenceWordClass b : ReferenceWordClass R.val) := by
  classical
  let _ := M.inner_normal
  let w := referenceWordClass b
  have ht (g k : K) : QuotientGroup.mk (s := H) g = QuotientGroup.mk k ↔ g • w = k • w := by
    rw [QuotientGroup.eq]
    change ((g⁻¹ * k) • (fun _ : Fin 1 => w) = (fun _ => w)) ↔ _
    rw [mul_smul,inv_smul_eq_iff]
    constructor
    · intro h
      exact (congrFun h 0).symm
    · intro h
      exact funext fun _ => h.symm
  let f : K ⧸ H → ReferenceWordOrbit M b := fun c => ⟨c.out • w,by
    obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective c.out
    have he : p a = c.out := ha
    rw [←he]
    exact ⟨a,rfl⟩⟩
  have hf : Bijective f := by
    constructor
    · intro c d h
      have he : c.out • w = d.out • w := congrArg Subtype.val h
      exact (Quotient.out_eq c).symm.trans
        (((ht _ _).mpr he).trans (Quotient.out_eq d))
    · rintro ⟨v,a,ha⟩
      let c : K ⧸ H := QuotientGroup.mk (p a)
      refine ⟨c,Subtype.ext ?_⟩
      have he : c.out • w = (p a) • w := (ht _ _).mp (Quotient.out_eq c)
      exact he.trans ha
  exact ⟨Equiv.ofBijective f hf,fun _ => rfl⟩

variable {g : ℕ} {D : ReferencePants R P g} {L : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates D L) (B : BorderedWP.InversePrecompositionAction P L M)
  (i : Fin (pantsDimension g n))
local notation "W" => BorderedWP.MarkedClass P L
local notation "lengthAt" x:max => (C.chart x).val.1 i
local notation "axisH" => referenceOrderedTupleStabilizer M
  (fun _ : Fin 1 => (D.axis i).deck)

theorem positive_orbit_test_as_coset_sum (F : ℝ → ℝ≥0∞) (x : W) :
    referenceOrbitLengthTest M (D.axis i).deck F (BorderedWP.forgetMarking P L x) =
      ∑' c : K ⧸ axisH, F (lengthAt (BorderedWP.move P L B c.out⁻¹ x)) := by
  obtain ⟨e,he⟩ := exists_singleton_coset_word_equiv M (D.axis i).deck
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  rw [←hx]
  change referenceOrbitLengthTest M _ F (BorderedWP.toModuli ρ) = _
  rw [referenceOrbitLengthTest_toModuli,←e.tsum_eq
    (fun w : ReferenceWordOrbit M (D.axis i).deck => F (referenceWordLength ρ w.val))]
  refine tsum_congr fun c => ?_
  let _ := M.inner_normal
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective c.out
  have he' : p a = c.out := ha
  rw [he,←he',←map_inv,BorderedWP.move,B.on_representatives,C.actualLength]
  rfl

end WP.V5.GenuineChildCut
