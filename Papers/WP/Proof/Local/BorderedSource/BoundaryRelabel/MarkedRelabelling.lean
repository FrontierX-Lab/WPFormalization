import Papers.WP.Proof.Local.BorderedWP.QuotientAction
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance
import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Local.CoreMarking.Power
import Papers.WP.Proof.Local.CoreMarking.Ends
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup

/-! An orientation-compatible permutation of actual reference peripheral
classes transports the original mixed-end holonomy slices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels
open WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking WP.V5.Local.FullWordCut

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)

/-- An orientation-compatible relabelling of the actual reference deck group
permutes the primitive peripheral classes. Individual catalogue generators
may be chosen with either orientation. -/
structure PeripheralRelabelling (sigma : Equiv.Perm (Fin n)) where
  deck : MulAut (Deck R.val)
  peripheral : ∀ i, pslConjugateOrInverse (P.generator (sigma i)) (deck (P.generator i))
  lift : ℍ ≃ₜ ℍ
  lift_isotopy : IsotopicToIdentity lift
  lift_equivariant : ∀ (b : Deck R.val) (z : ℍ),
    lift ((b : PSL2) • z) = (deck b : PSL2) • lift z

private theorem isotopy_trans {f g : ℍ ≃ₜ ℍ}
    (hf : IsotopicToIdentity f) (hg : IsotopicToIdentity g) :
    IsotopicToIdentity (f.trans g) := by
  obtain ⟨F,hF₀,hF₁,hF,hFi⟩ := hf
  obtain ⟨G,hG₀,hG₁,hG,hGi⟩ := hg
  refine ⟨fun t => (F t).trans (G t),?_,?_,hG.comp (continuous_fst.prodMk hF),
    hFi.comp (continuous_fst.prodMk hGi)⟩
  · change (F ⟨0,by norm_num⟩).trans (G ⟨0,by norm_num⟩) = Homeomorph.refl ℍ
    rw [hF₀,hG₀]
    rfl
  · change (F ⟨1,by norm_num⟩).trans (G ⟨1,by norm_num⟩) = f.trans g
    rw [hF₁,hG₁]

private theorem isotopy_symm {f : ℍ ≃ₜ ℍ} (hf : IsotopicToIdentity f) :
    IsotopicToIdentity f.symm := by
  obtain ⟨F,hF₀,hF₁,hF,hFi⟩ := hf
  exact ⟨fun t => (F t).symm,congrArg Homeomorph.symm hF₀,congrArg Homeomorph.symm hF₁,hFi,hF⟩

namespace PeripheralRelabelling

def symm {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma) :
    PeripheralRelabelling P sigma.symm where
  deck := r.deck.symm
  peripheral j := by
    obtain ⟨b,hb | hb⟩ := r.peripheral (sigma.symm j)
    · rw [sigma.apply_symm_apply] at hb
      refine ⟨r.deck.symm b⁻¹,Or.inl ?_⟩
      apply r.deck.injective
      simp only [MulEquiv.apply_symm_apply,map_mul,map_inv,hb]
      group
    · rw [sigma.apply_symm_apply] at hb
      refine ⟨r.deck.symm b⁻¹,Or.inr ?_⟩
      apply r.deck.injective
      simp only [MulEquiv.apply_symm_apply,map_mul,map_inv,hb]
      group
  lift := r.lift.symm
  lift_isotopy := isotopy_symm r.lift_isotopy
  lift_equivariant b z := by
    apply r.lift.injective
    rw [r.lift.apply_symm_apply,r.lift_equivariant, r.deck.apply_symm_apply,r.lift.apply_symm_apply]

def precompose {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (rho : Representation R) : Representation R :=
  ⟨rho.hom.comp r.deck.toMonoidHom⟩

private theorem precompose_range {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (rho : Representation R) :
    (r.precompose P rho).hom.range = rho.hom.range := by
  change (rho.hom.comp r.deck.toMonoidHom).range = _
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr r.deck.surjective,Subgroup.map_top]

private theorem precompose_marking {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (rho : Representation R)
    (h : HasGeometricMarking R rho) : HasGeometricMarking R (r.precompose P rho) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨r.lift.trans f,isotopy_trans r.lift_isotopy hf,?_⟩
  intro d z
  change f (r.lift ((d : PSL2) • z)) = rho.hom (r.deck d) • f (r.lift z)
  rw [r.lift_equivariant,he]

private theorem peripheral_power {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ) (d : Deck R.val) :
    (∃ (j : Fin n) (c : Deck R.val) (m : ℤ), L j = 0 ∧ m ≠ 0 ∧
      r.deck d = c * (P.generator j)^m * c⁻¹) ↔
    ∃ (i : Fin n) (c : Deck R.val) (m : ℤ), (L ∘ sigma) i = 0 ∧ m ≠ 0 ∧
      d = c * (P.generator i)^m * c⁻¹ := by
  have hPower (i : Fin n) : PowerClass (P.generator (sigma i)) (r.deck d) ↔
      PowerClass (P.generator i) d :=
    (powerClass_of_conjugateOrInverse _ _ _ (r.peripheral i)).symm.trans
      (powerClass_equiv r.deck (P.generator i) d)
  constructor
  · rintro ⟨j,c,m,hL,hm,hd⟩
    obtain ⟨i,rfl⟩ := sigma.surjective j
    obtain ⟨b,k,hk,hb⟩ := (hPower i).mp ⟨c,m,hm,hd⟩
    exact ⟨i,b,k,hL,hk,hb⟩
  · rintro ⟨i,c,m,hL,hm,hd⟩
    obtain ⟨b,k,hk,hb⟩ := (hPower i).mpr ⟨c,m,hm,hd⟩
    exact ⟨sigma i,b,k,hL,hk,hb⟩

private theorem peripheral_image {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L) (i : Fin n) :
    pslConjugateOrInverse
      (⟨rho.val.hom (P.generator (sigma i)),⟨_,rfl⟩⟩ : Deck (markedImage rho))
      ⟨rho.val.hom (r.deck (P.generator i)),⟨_,rfl⟩⟩ := by
  obtain ⟨b,hb | hb⟩ := r.peripheral i
  · refine ⟨⟨rho.val.hom b,⟨b,rfl⟩⟩,Or.inl (Subtype.ext ?_)⟩
    change rho.val.hom (r.deck (P.generator i)) =
      rho.val.hom b * rho.val.hom (P.generator (sigma i)) * (rho.val.hom b)⁻¹
    rw [hb,map_mul,map_mul,map_inv]
  · refine ⟨⟨rho.val.hom b,⟨b,rfl⟩⟩,Or.inr (Subtype.ext ?_)⟩
    change rho.val.hom (r.deck (P.generator i)) =
      rho.val.hom b * (rho.val.hom (P.generator (sigma i)))⁻¹ * (rho.val.hom b)⁻¹
    rw [hb,map_mul,map_mul,map_inv,map_inv]

private theorem peripheral_image_symm {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L) (i : Fin n) :
    pslConjugateOrInverse
      (⟨rho.val.hom (r.deck (P.generator i)),⟨_,rfl⟩⟩ : Deck (markedImage rho))
      ⟨rho.val.hom (P.generator (sigma i)),⟨_,rfl⟩⟩ := by
  obtain ⟨b,hb | hb⟩ := r.peripheral_image P L rho i
  · exact ⟨b⁻¹,Or.inl (by rw [hb]; group)⟩
  · exact ⟨b⁻¹,Or.inr (by rw [hb]; group)⟩

theorem precompose_mixedAdmissible {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L) :
    MixedAdmissible P (L ∘ sigma) (r.precompose P rho.val) := by
  have hRange := r.precompose_range P rho.val
  have hD : DiscreteTopology (r.precompose P rho.val).hom.range :=
    hRange.symm ▸ rho.property.discrete
  have hT : WP.V5.Local.TorsionFree (r.precompose P rho.val).hom.range :=
    hRange.symm ▸ rho.property.torsionFree
  have hI : representationImage R (r.precompose P rho.val) hD hT = markedImage rho := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.toSubgroup_injective
    exact hRange
  refine ⟨fun i => rho.property.nonnegative (sigma i),
    rho.property.faithful.comp r.deck.injective,hD,hT,
    r.precompose_marking P rho.val rho.property.marking,?_,?_,?_,?_,?_,?_⟩
  · intro d
    change IsParabolicPSL (rho.val.hom (r.deck d)) ↔ _
    exact (rho.property.cusps (r.deck d)).trans (r.peripheral_power P L d)
  · intro i hi
    exact axial_of_conjugateOrInverse _ _ (r.peripheral_image_symm P L rho i)
      (rho.property.boundary_axial (sigma i) hi)
  · intro i hi
    exact (physicalLength_of_conjugateOrInverse _ _ _ (r.peripheral_image P L rho i)).trans
      (rho.property.boundary_length (sigma i) hi)
  · intro i hi
    obtain ⟨b,hb⟩ := r.peripheral i
    let delta : Deck (markedImage rho) := ⟨rho.val.hom b,⟨b,rfl⟩⟩
    change axisSet (rho.val.hom (r.deck (P.generator i))) ⊆ _
    rw [hRange]
    have hAxis : axisSet (rho.val.hom (r.deck (P.generator i))) =
        (Homeomorph.smul (delta : PSL2)) '' axisSet (rho.val.hom (P.generator (sigma i))) := by
      rcases hb with hb | hb
      · rw [hb,map_mul,map_mul,map_inv,axisSet_conjugate]
        rfl
      · rw [hb,map_mul,map_mul,map_inv,map_inv,axisSet_conjugate,axisSet_inv]
        rfl
    have hCore : (Homeomorph.smul (delta : PSL2)) ''
        frontier (CoreCover.coreDomain rho.val.hom.range) =
        frontier (CoreCover.coreDomain rho.val.hom.range) := by
      rw [Homeomorph.image_frontier]
      exact congrArg frontier (coreDomain_smul (markedImage rho) delta)
    rw [hAxis]
    exact (image_mono (rho.property.boundary_frontier (sigma i) hi)).trans_eq hCore
  · rw [hRange]
    exact rho.property.core_interior_nonempty
  · rw [hI]
    exact rho.property.core_finite

def move {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L) : BorderedWP.MarkedRepresentation P (L ∘ sigma) :=
  ⟨r.precompose P rho.val,r.precompose_mixedAdmissible P L rho⟩

@[simp] theorem move_image_group {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) (rho : BorderedWP.MarkedRepresentation P L) :
    (markedImage (r.move P L rho)).val.group = (markedImage rho).val.group :=
  r.precompose_range P rho.val

theorem continuous_move {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) : Continuous (r.move P L) := by
  have hRaw : Continuous (fun rho : Representation R => fun d : Deck R.val => rho.hom d) :=
    continuous_induced_dom
  have hCoords := hRaw.comp
    (continuous_subtype_val : Continuous (fun rho : BorderedWP.MarkedRepresentation P L => rho.val))
  unfold move
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  change Continuous (fun rho : BorderedWP.MarkedRepresentation P L => rho.val.hom (r.deck d))
  exact (continuous_apply (r.deck d)).comp hCoords

open WP.V5.Local.WPSource (geometricMarkingChange_one geometricMarkingChange_mul geometricMarkingChange_inv)

private theorem conjugate_geometricMarkingChange {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) {a : MulAut (Deck R.val)}
    (ha : GeometricMarkingChange P a) :
    GeometricMarkingChange P (r.deck.symm * a * r.deck) := by
  constructor
  · intro i
    obtain ⟨b,hb⟩ := r.peripheral i
    obtain ⟨c,hc⟩ := ha.1 (sigma i)
    let d := a b*c*b⁻¹
    refine ⟨r.deck.symm d,?_⟩
    apply r.deck.injective
    change r.deck (r.deck.symm (a (r.deck (P.generator i)))) =
      r.deck (r.deck.symm d * P.generator i * (r.deck.symm d)⁻¹)
    rw [r.deck.apply_symm_apply,map_mul,map_mul,map_inv,r.deck.apply_symm_apply]
    rcases hb with hb | hb
    · rw [hb,map_mul,map_mul,map_inv,hc]
      dsimp only [d]
      group
    · rw [hb,map_mul,map_mul,map_inv,map_inv,hc]
      dsimp only [d]
      group
  · obtain ⟨f,hf,hEq⟩ := ha.2
    refine ⟨(r.lift.trans f).trans r.lift.symm,
      isotopy_trans (isotopy_trans r.lift_isotopy hf) (isotopy_symm r.lift_isotopy),?_⟩
    intro b z
    change r.lift.symm (f (r.lift ((b : PSL2) • z))) =
      (r.deck.symm (a (r.deck b)) : PSL2) • r.lift.symm (f (r.lift z))
    rw [r.lift_equivariant,hEq]
    exact (r.symm P).lift_equivariant (a (r.deck b)) (f (r.lift z))

private theorem move_conjugate {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) (rho tau : BorderedWP.MarkedRepresentation P L)
    (h : RepresentationConjugate rho.val tau.val) :
    RepresentationConjugate (r.move P L rho).val (r.move P L tau).val := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun b => hc (r.deck b)⟩

private theorem move_orbit {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) (rho tau : BorderedWP.MarkedRepresentation P L)
    (h : BorderedWP.MarkingOrbit rho tau) :
    BorderedWP.MarkingOrbit (r.move P L rho) (r.move P L tau) := by
  obtain ⟨a,ha,c,hc⟩ := h
  refine ⟨r.deck.symm * a * r.deck,r.conjugate_geometricMarkingChange P ha,c,?_⟩
  intro b
  change tau.val.hom (r.deck b) =
    c⁻¹ * rho.val.hom (r.deck (r.deck.symm (a (r.deck b)))) * c
  rw [r.deck.apply_symm_apply]
  exact hc (r.deck b)

def moveMarkedClass {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) : BorderedWP.MarkedClass P L → BorderedWP.MarkedClass P (L ∘ sigma) :=
  Quot.map (r.move P L) (r.move_conjugate P L)

def moveModuli {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) : Moduli P L → Moduli P (L ∘ sigma) :=
  Quot.map (r.move P L) (r.move_orbit P L)

theorem continuous_moveMarkedClass {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ) :
    Continuous (r.moveMarkedClass P L) :=
  continuous_quot_map (f := r.move P L)
    (r := fun rho tau : BorderedWP.MarkedRepresentation P L => RepresentationConjugate rho.val tau.val)
    (r' := fun rho tau : BorderedWP.MarkedRepresentation P (L ∘ sigma) =>
      RepresentationConjugate rho.val tau.val)
    (r.move_conjugate P L) (r.continuous_move P L)

theorem continuous_moveModuli {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) : Continuous (r.moveModuli P L) :=
  continuous_quot_map (r.move_orbit P L) (r.continuous_move P L)

private theorem cancelled_lengths (sigma : Equiv.Perm (Fin n)) (L : Fin n → ℝ) :
    (L ∘ sigma) ∘ sigma.symm = L := by
  funext i
  simp only [Function.comp_apply,sigma.apply_symm_apply]

/-- Pull a marked representation on the permuted slice back to the original labels. -/
def backMove {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) (tau : BorderedWP.MarkedRepresentation P (L ∘ sigma)) :
    BorderedWP.MarkedRepresentation P L := by
  refine ⟨(r.symm P).precompose P tau.val,?_⟩
  have h := (r.symm P).precompose_mixedAdmissible P (L ∘ sigma) tau
  rwa [cancelled_lengths sigma L] at h

private theorem backMove_orbit {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) (rho tau : BorderedWP.MarkedRepresentation P (L ∘ sigma))
    (h : BorderedWP.MarkingOrbit rho tau) :
    BorderedWP.MarkingOrbit (r.backMove P L rho) (r.backMove P L tau) := by
  obtain ⟨a,ha,c,hc⟩ := (r.symm P).move_orbit P (L ∘ sigma) rho tau h
  exact ⟨a,ha,c,hc⟩

private theorem continuous_backMove {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) : Continuous (r.backMove P L) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp ((r.symm P).continuous_move P (L ∘ sigma))

private theorem representation_eq_of_hom {L : Fin n → ℝ}
    {rho tau : BorderedWP.MarkedRepresentation P L}
    (h : ∀ b : Deck R.val, rho.val.hom b = tau.val.hom b) : rho = tau := by
  obtain ⟨⟨r⟩,hr⟩ := rho
  obtain ⟨⟨t⟩,ht⟩ := tau
  obtain rfl : r = t := MonoidHom.ext h
  rfl

/-- Genuine topological transport on the full individually labelled moduli
quotients. It preserves the represented unlabelled PSL groups. -/
def moduliHomeomorph {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) : Moduli P L ≃ₜ Moduli P (L ∘ sigma) where
  toFun := r.moveModuli P L
  invFun := Quot.map (r.backMove P L) (r.backMove_orbit P L)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ rho =>
      change toModuli (r.backMove P L (r.move P L rho)) = toModuli rho
      apply congrArg toModuli
      apply representation_eq_of_hom P
      intro b
      change rho.val.hom (r.deck (r.deck.symm b)) = rho.val.hom b
      rw [r.deck.apply_symm_apply]
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ rho =>
      change toModuli (r.move P L (r.backMove P L rho)) = toModuli rho
      apply congrArg toModuli
      apply representation_eq_of_hom P
      intro b
      change rho.val.hom (r.deck.symm (r.deck b)) = rho.val.hom b
      rw [r.deck.symm_apply_apply]
  continuous_toFun := r.continuous_moveModuli P L
  continuous_invFun := continuous_quot_map (r.backMove_orbit P L) (r.continuous_backMove P L)

@[simp] theorem moduliHomeomorph_rep {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) (rho : BorderedWP.MarkedRepresentation P L) :
    r.moduliHomeomorph P L (toModuli rho) = toModuli (r.move P L rho) := rfl

private theorem markingOrbit_eqv (L : Fin n → ℝ) :
    Equivalence (BorderedWP.MarkingOrbit (P := P) (L := L)) := by
  constructor
  · intro rho
    exact ⟨1,geometricMarkingChange_one P,1,fun d => by simp⟩
  · rintro rho tau ⟨a,ha,c,hc⟩
    refine ⟨a⁻¹,geometricMarkingChange_inv P ha,c⁻¹,fun b => ?_⟩
    have he : tau.val.hom (a⁻¹ b) = c⁻¹*rho.val.hom b*c := by
      simpa only [MulAut.inv_apply,MulEquiv.apply_symm_apply] using hc (a⁻¹ b)
    rw [he]
    group
  · rintro rho tau eta ⟨a,ha,b,hb⟩ ⟨c,hc,d,hd⟩
    refine ⟨a*c,geometricMarkingChange_mul P ha hc,b*d,fun e => ?_⟩
    rw [hd,hb]
    change d⁻¹*(b⁻¹*rho.val.hom (a (c e))*b)*d =
      (b*d)⁻¹*rho.val.hom (a (c e))*(b*d)
    group

theorem image_group_conjugate_of_toModuli_eq (L : Fin n → ℝ)
    (rho tau : BorderedWP.MarkedRepresentation P L) (h : toModuli rho = toModuli tau) :
    ∃ C : PSL2, (markedImage rho).val.group.map (MulAut.conj C).toMonoidHom =
      (markedImage tau).val.group := by
  obtain ⟨a,_ha,c,hc⟩ := (markingOrbit_eqv P L).eqvGen_iff.mp (Quot.eqvGen_exact h)
  use c⁻¹
  change rho.val.hom.range.map (MulAut.conj c⁻¹).toMonoidHom = tau.val.hom.range
  ext b
  constructor
  · rintro ⟨x, ⟨d,rfl⟩, rfl⟩
    use a.symm d
    rw [hc,a.apply_symm_apply]
    simp
  · rintro ⟨d,rfl⟩
    exact ⟨rho.val.hom (a d),⟨a d,rfl⟩,by rw [hc]; simp⟩

theorem moduliHomeomorph_image_group_conjugacy {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ)
    (rho : BorderedWP.MarkedRepresentation P L)
    (tau : BorderedWP.MarkedRepresentation P (L ∘ sigma))
    (h : r.moduliHomeomorph P L (toModuli rho) = toModuli tau) :
    ∃ C : PSL2, (markedImage rho).val.group.map (MulAut.conj C).toMonoidHom =
      (markedImage tau).val.group := by
  rw [moduliHomeomorph_rep] at h
  obtain ⟨C,hC⟩ := image_group_conjugate_of_toModuli_eq P (L ∘ sigma) (r.move P L rho) tau h
  rw [move_image_group] at hC
  exact ⟨C,hC⟩

private theorem backMove_conjugate {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) (rho tau : BorderedWP.MarkedRepresentation P (L ∘ sigma))
    (h : RepresentationConjugate rho.val tau.val) :
    RepresentationConjugate (r.backMove P L rho).val (r.backMove P L tau).val := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun d => hc (r.deck.symm d)⟩

def markedHomeomorph {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (L : Fin n → ℝ) : BorderedWP.MarkedClass P L ≃ₜ BorderedWP.MarkedClass P (L ∘ sigma) where
  toFun := r.moveMarkedClass P L
  invFun := Quot.map (r.backMove P L) (r.backMove_conjugate P L)
  left_inv := by
    intro q
    induction q using Quot.ind with
    | _ rho =>
      change toMarkedClass (r.backMove P L (r.move P L rho)) = toMarkedClass rho
      apply congrArg BorderedWP.toMarkedClass
      apply representation_eq_of_hom P
      intro b
      change rho.val.hom (r.deck (r.deck.symm b)) = rho.val.hom b
      rw [r.deck.apply_symm_apply]
  right_inv := by
    intro q
    induction q using Quot.ind with
    | _ rho =>
      change toMarkedClass (r.move P L (r.backMove P L rho)) = toMarkedClass rho
      apply congrArg BorderedWP.toMarkedClass
      apply representation_eq_of_hom P
      intro b
      change rho.val.hom (r.deck.symm (r.deck b)) = rho.val.hom b
      rw [r.deck.symm_apply_apply]
  continuous_toFun := r.continuous_moveMarkedClass P L
  continuous_invFun := continuous_quot_map (f := r.backMove P L)
    (r := fun rho tau : BorderedWP.MarkedRepresentation P (L ∘ sigma) => RepresentationConjugate rho.val tau.val)
    (r' := fun rho tau : BorderedWP.MarkedRepresentation P L => RepresentationConjugate rho.val tau.val)
    (r.backMove_conjugate P L) (r.continuous_backMove P L)

theorem forgetMarking_markedHomeomorph {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ) (x : BorderedWP.MarkedClass P L) :
    BorderedWP.forgetMarking P (L ∘ sigma) (r.markedHomeomorph P L x) =
      r.moduliHomeomorph P L (BorderedWP.forgetMarking P L x) := by
  induction x using Quot.ind with
  | _ rho => rfl

private def geometricAutRelabel {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (M : WPSource.GeometricMarkingGroup P) : M.geometricAut ≃* M.geometricAut where
  toFun a := ⟨r.deck.symm * a.val * r.deck,(M.geometric_mem _).mpr
    (r.conjugate_geometricMarkingChange P ((M.geometric_mem _).mp a.property))⟩
  invFun a := ⟨r.deck * a.val * r.deck.symm,(M.geometric_mem _).mpr
    ((r.symm P).conjugate_geometricMarkingChange P ((M.geometric_mem _).mp a.property))⟩
  left_inv a := by
    apply Subtype.ext
    change r.deck * (r.deck⁻¹*a.val*r.deck)*r.deck⁻¹ = a.val
    group
  right_inv a := by
    apply Subtype.ext
    change r.deck⁻¹ * (r.deck*a.val*r.deck⁻¹)*r.deck = a.val
    group
  map_mul' a b := by
    apply Subtype.ext
    change r.deck⁻¹*(a.val*b.val)*r.deck =
      (r.deck⁻¹*a.val*r.deck)*(r.deck⁻¹*b.val*r.deck)
    group

private theorem geometricAutRelabel_mem_inner {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (M : WPSource.GeometricMarkingGroup P)
    (a : M.geometricAut) (ha : a ∈ M.inner) :
    r.geometricAutRelabel P M a ∈ M.inner := by
  obtain ⟨b,hb⟩ := (M.inner_mem a).mp ha
  apply (M.inner_mem _).mpr
  use r.deck.symm b
  change r.deck.symm*a.val*r.deck = MulAut.conj (r.deck.symm b)
  rw [hb]
  apply MulEquiv.ext
  intro d
  change r.deck.symm ((MulAut.conj b) (r.deck d)) =
    (MulAut.conj (r.deck.symm b)) d
  simp only [MulAut.conj_apply,map_mul,map_inv,r.deck.symm_apply_apply]

private theorem geometricAutRelabel_inner {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (M : WPSource.GeometricMarkingGroup P) :
    M.inner.map (r.geometricAutRelabel P M).toMonoidHom = M.inner := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact r.geometricAutRelabel_mem_inner P M b hb
  · intro ha
    refine ⟨(r.geometricAutRelabel P M).symm a,?_,(r.geometricAutRelabel P M).apply_symm_apply a⟩
    exact (r.symm P).geometricAutRelabel_mem_inner P M a ha

def mappingClassRelabel {sigma : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P sigma)
    (M : WPSource.GeometricMarkingGroup P) : MulAut (WPSource.MappingClass P M) := by
  let : M.inner.Normal := M.inner_normal
  exact QuotientGroup.congr M.inner M.inner (r.geometricAutRelabel P M) (r.geometricAutRelabel_inner P M)

private theorem mappingClassRelabel_rep {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (M : WPSource.GeometricMarkingGroup P)
    (a : M.geometricAut) :
    r.mappingClassRelabel P M (WPSource.mappingClassOf P M a) =
      WPSource.mappingClassOf P M (r.geometricAutRelabel P M a) := rfl

theorem markedHomeomorph_equivariant {sigma : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P sigma) (L : Fin n → ℝ) (M : WPSource.GeometricMarkingGroup P)
    (C : BorderedWP.InversePrecompositionAction P L M)
    (C' : BorderedWP.InversePrecompositionAction P (L ∘ sigma) M)
    (a : WPSource.MappingClass P M) (x : BorderedWP.MarkedClass P L) :
    r.markedHomeomorph P L (BorderedWP.move P L C a x) =
      BorderedWP.move P (L ∘ sigma) C' (r.mappingClassRelabel P M a) (r.markedHomeomorph P L x) := by
  let : M.inner.Normal := M.inner_normal
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective M.inner a
  induction x using Quot.ind with
  | _ rho =>
    change r.markedHomeomorph P L (C.action.smul (WPSource.mappingClassOf P M b) (toMarkedClass rho)) =
      C'.action.smul (r.mappingClassRelabel P M (WPSource.mappingClassOf P M b))
        (toMarkedClass (r.move P L rho))
    rw [C.on_representatives, mappingClassRelabel_rep,C'.on_representatives]
    apply congrArg BorderedWP.toMarkedClass
    apply representation_eq_of_hom P
    intro d
    change rho.val.hom (b.val.symm (r.deck d)) =
      rho.val.hom (r.deck ((r.geometricAutRelabel P M b).val.symm d))
    congr 1
    apply r.deck.symm_apply_eq.mp
    change r.deck.symm (b.val.symm (r.deck d)) =
      (r.geometricAutRelabel P M b).val.symm d
    apply (r.geometricAutRelabel P M b).val.injective
    change r.deck.symm (b.val (r.deck (r.deck.symm (b.val.symm (r.deck d))))) =
      (r.geometricAutRelabel P M b).val ((r.geometricAutRelabel P M b).val.symm d)
    simp only [MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]

#print axioms markedHomeomorph_equivariant

#print axioms moduliHomeomorph
#print axioms moduliHomeomorph_image_group_conjugacy

#print axioms precompose_mixedAdmissible
#print axioms move_image_group
#print axioms continuous_move

end PeripheralRelabelling

end WP.V5.BoundaryRelabelProposal
