import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSimplePole

/-! Global functions obtained after removal of the possible simple pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable


variable {K : Type} [Field K] {Y Z : Scheme.{0}}
    (y : pt K ⟶ Y) [IsClosedImmersion y]
local notation "res" => openCoefficientRestriction
local notation "D" => actualSectionComplement y
local notation "o" => IsLocalRing.closedPoint K

variable (π : Y ⟶ pt K) (hy : y ≫ π = 𝟙 _) {V : Y.Opens}

theorem top_pair {P Q : Y.Opens} (hc : ⊤ ≤ P ⊔ Q) (z : Γ(Y,P)) (w : Γ(Y,Q))
    (he : res (inf_le_left : P ⊓ Q ≤ P) z = res inf_le_right w) :
    ∃ c : Γ(Y,⊤), res le_top c = z ∧ res le_top c = w := by
  let S : Bool → Y.Opens | false => P | true => Q
  let d : ∀ i, Γ(Y, S i) | false => z | true => w
  have hs : ⊤ ≤ iSup S := by simpa only [iSup_bool_eq,S,sup_comm] using hc
  have hd : TopCat.Presheaf.IsCompatible Y.presheaf S d := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he
    · let k : Q ⊓ P ≤ P ⊓ Q := (inf_comm Q P).le
      have ha := congrArg (res k) he
      simp only [← RingHom.comp_apply,← openCoefficientRestriction_trans] at ha
      exact ha.symm
    · rfl
  obtain ⟨c,hc',_⟩ := Y.sheaf.existsUnique_gluing' S ⊤ (fun _ => homOfLE le_top) hs d hd
  exact ⟨c,hc' false,hc' true⟩

theorem remove_pole (hV : IsAffineOpen V) (hx : y o ∈ V)
    (t : Γ(Y,V)) (he : RingHom.ker (y.app V).hom = Ideal.span {t})
    (b : Γ(Y,V)) (w : Γ(Y,D))
    (hw : res (inf_le_left : V ⊓ D ≤ V) t * res inf_le_right w = res inf_le_left b)
    (hb : y.app V b = 0) :
    ∃ c : Γ(Y,⊤), res le_top c = w ∧ b = t * res le_top c := by
  have hdiv : b ∈ Ideal.span {t} := by rw [← he]; exact hb
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hdiv
  have hu : IsUnit (res (inf_le_left : V ⊓ D ≤ V) t) := by
    let l := (zero_open y hV hx t he).ge
    have hh : IsUnit (res (Y.basicOpen_le t) t) := Y.toRingedSpace.isUnit_res_basicOpen t
    have hh' := hh.map (res l)
    rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans] at hh'
    exact hh'
  have hc : ⊤ ≤ V ⊔ D := by
    intro x _
    by_cases he : x ∈ Set.range y
    · obtain ⟨z,rfl⟩ := he
      rw [Subsingleton.elim z (o)]
      exact Or.inl hx
    · exact Or.inr he
  rw [ha,map_mul] at hw
  obtain ⟨c,hc',hc''⟩ := top_pair hc a w (hu.mul_left_cancel hw.symm)
  exact ⟨c,hc'',by rw [hc',ha]⟩

include hy in
theorem pole_constant [IsIntegral Y] {g : ℕ} (P : PrestableFieldFibre π g)
    (hV : IsAffineOpen V) (hx : y o ∈ V)
    (t : Γ(Y,V)) (hr : IsRegular t) (he : RingHom.ker (y.app V).hom = Ideal.span {t})
    (b : Γ(Y,V)) (w : Γ(Y,D))
    (hw : res (inf_le_left : V ⊓ D ≤ V) t * res inf_le_right w = res inf_le_left b)
    (hg : y.app V b = 0 ∨ ¬ Subsingleton (nativeStructureCohomology π 1)) :
    ∃ c : K, res le_top (constants π c) = w ∧ b = t * res le_top (constants π c) := by
  let _ := P.proper
  have hb : y.app V b = 0 :=
    hg.elim id (fun h => pole_numerator y π hy P.dimension h hV hx t hr he b w hw)
  obtain ⟨d,h₁,h₂⟩ := remove_pole y hV hx t he b w hw hb
  obtain ⟨c,rfl⟩ := P.constants.surjective d
  exact ⟨c,h₁,h₂⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
