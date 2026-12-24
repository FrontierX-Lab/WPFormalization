import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveGradedIsoCoherence
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjSubcoverNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingSubcover

/-! The actual graded section ring is unchanged by an isomorphism of
rank-one sheaves with different original open frame atlases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {M N : X.Modules}

private abbrev UnitOn (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

private abbrev framesOn (M : X.Modules) {ι : Type} (O : ι → X.Opens) :=
  ∀ i, M.over (O i) ≅ UnitOn (O i)

private def frameThroughIso (e : M ≅ N) {U : X.Opens} (F : N.over U ≅ UnitOn U) :
    M.over U ≅ UnitOn U :=
  (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso e ≪≫ F

private theorem frameThroughIso_sections (e : M ≅ N) {U V : X.Opens}
    (F : N.over U ≅ UnitOn U) (h : V ≤ U) (s : Γ(M, V)) :
    actualOpenFrameSections (frameThroughIso e F) h s =
      actualOpenFrameSections F h (e.hom.val.app (op V) s) :=
  rfl

private theorem frameThroughIso_transition_eq (e : M ≅ N) {ι : Type} (O : ι → X.Opens)
    (F : framesOn N O) (i j : ι) :
    actualOpenFrameTransition O (fun k => frameThroughIso e (F k)) i j =
      actualOpenFrameTransition O F i j := by
  let W := O i ⊓ O j
  let hi : W ≤ O i := inf_le_left
  let hj : W ≤ O j := inf_le_right
  let E := fun k => frameThroughIso e (F k)
  let s := (actualOpenFrameSections (E j) hj).symm (1 : Γ(X, W))
  have hs : actualOpenFrameSections (E j) hj s = 1 :=
    (actualOpenFrameSections (E j) hj).apply_symm_apply 1
  have hs' : actualOpenFrameSections (F j) hj (e.hom.val.app (op W) s) = 1 :=
    (frameThroughIso_sections e (F j) hj s).symm.trans hs
  have h := actualOpenFrameTransition_sections O E (i := i) (j := j) hi hj s
  have h' := actualOpenFrameTransition_sections O F (i := i) (j := j) hi hj
    (e.hom.val.app (op W) s)
  rw [hs, mul_one] at h
  rw [hs', mul_one] at h'
  have hι := frameThroughIso_sections e (F i) hi s
  apply Units.ext
  let R := (X.presheaf.map (homOfLE (le_inf hi hj)).op).hom
  have hR : R = RingHom.id Γ(X, W) := by
    change (X.presheaf.map ((𝟙 W).op)).hom = RingHom.id Γ(X, W)
    rw [op_id, X.presheaf.map_id]
    rfl
  have hCoeff : R (actualOpenFrameTransition O E i j) =
      R (actualOpenFrameTransition O F i j) := h.symm.trans (hι.trans h')
  rw [hR] at hCoeff
  exact hCoeff

private abbrev transitionSections {ι : Type} (O : ι → X.Opens) (F : framesOn M O)
    (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j

private abbrev framedRing {ι : Type} (O : ι → X.Opens) (F : framesOn M O) :=
  actualZariskiLineSectionRing O (transitionSections O F)

private abbrev framedGrade {ι : Type} (O : ι → X.Opens) (F : framesOn M O) (d : ℕ) :=
  actualZariskiLineSectionRing_grade O (transitionSections O F) d

private def restrictFramedRing {ι κ : Type} (O : ι → X.Opens) (F : framesOn M O)
    (r : κ → ι) (h : iSup (fun k => O (r k)) = ⊤) :
    framedRing O F ≃ₐ[Γ(X, ⊤)] framedRing (fun k => O (r k)) (fun k => F (r k)) where
  __ := actualZariskiLineSectionRing_subcoverIso O (transitionSections O F) r
    (actualOpenFrameTransition_diagonal O F)
    (fun i j l => actualOpenFrameTransition_cocycle O F i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) h
  commutes' := actualZariskiLineSectionRing_subcoverHom_structureMap O (transitionSections O F) r

private def transitionRingCongr {ι : Type} {O : ι → X.Opens}
    {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v) :
    actualZariskiLineSectionRing O u ≃ₐ[Γ(X, ⊤)] actualZariskiLineSectionRing O v := by
  subst v
  exact AlgEquiv.refl

variable {ι κ : Type} (O : ι → X.Opens) (F : framesOn M O)
  (P : κ → X.Opens) (G : framesOn N P) (e : M ≅ N)

private abbrev unionOpens : ι ⊕ κ → X.Opens := Sum.elim O P

private def unionFrames : framesOn M (unionOpens O P) :=
  fun k => match k with
    | .inl i => F i
    | .inr j => frameThroughIso e (G j)

private theorem transportedTransition_eq :
    transitionSections P (fun j => frameThroughIso e (G j)) = transitionSections P G := by
  funext i j
  exact congrArg Units.val (frameThroughIso_transition_eq e P G i j)

/-- An actual isomorphism of rank-one modules gives an isomorphism of
their literal graded section rings, over the original structural sections
and for independently chosen actual covering frame atlases. -/
def actualRankOneSectionRing_isoOfSheafIso (hO : iSup O = ⊤) (hP : iSup P = ⊤) :
    framedRing O F ≃ₐ[Γ(X, ⊤)] framedRing P G :=
  (restrictFramedRing (unionOpens O P) (unionFrames O F P G e) Sum.inl hO).symm.trans
    ((restrictFramedRing (unionOpens O P) (unionFrames O F P G e) Sum.inr hP).trans
      (transitionRingCongr (transportedTransition_eq P G e)))

private theorem transitionRingCongr_mem_grade {ι : Type} {O : ι → X.Opens}
    {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v) (d : ℕ) (x : actualZariskiLineSectionRing O u) :
    transitionRingCongr h x ∈ actualZariskiLineSectionRing_grade O v d ↔
      x ∈ actualZariskiLineSectionRing_grade O u d := by
  subst v
  rfl

private theorem restrictFramedRing_mem_grade {ι κ : Type} (O : ι → X.Opens) (F : framesOn M O)
    (r : κ → ι) (h : iSup (fun k => O (r k)) = ⊤) (d : ℕ) (x : framedRing O F) :
    restrictFramedRing O F r h x ∈ framedGrade (fun k => O (r k)) (fun k => F (r k)) d ↔
      x ∈ framedGrade O F d :=
  actualZariskiLineSectionRing_subcoverIso_mem_grade O (transitionSections O F) r
    (actualOpenFrameTransition_diagonal O F)
    (fun i j l => actualOpenFrameTransition_cocycle O F i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) h d x

/-- The actual rank-one sheaf isomorphism carries every homogeneous
degree to the same degree on the original target frame atlas. -/
theorem actualRankOneSectionRing_isoOfSheafIso_mem_grade
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (d : ℕ) (x : framedRing O F) :
    actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP x ∈ framedGrade P G d ↔
      x ∈ framedGrade O F d := by
  let T := unionOpens O P
  let E := unionFrames O F P G e
  let eO := restrictFramedRing T E Sum.inl hO
  let eP := restrictFramedRing T E Sum.inr hP
  let h := transportedTransition_eq P G e
  let t := transitionRingCongr h
  change t (eP (eO.symm x)) ∈ _ ↔ _
  have hP' := restrictFramedRing_mem_grade T E Sum.inr hP d (eO.symm x)
  have hO' := restrictFramedRing_mem_grade T E Sum.inl hO d (eO.symm x)
  change eO (eO.symm x) ∈ framedGrade O F d ↔ _ at hO'
  rw [eO.apply_symm_apply] at hO'
  exact (transitionRingCongr_mem_grade h d (eP (eO.symm x))).trans (hP'.trans hO'.symm)

private abbrev framedPower {ι : Type} (O : ι → X.Opens) (F : framesOn M O) (d : ℕ) :=
  actualZariskiLinePowerSections O (transitionSections O F) d

private def restrictFramedPower {ι κ : Type} (O : ι → X.Opens) (F : framesOn M O)
    (r : κ → ι) (h : iSup (fun k => O (r k)) = ⊤) (d : ℕ) :
    framedPower O F d ≃ₗ[Γ(X, ⊤)] framedPower (fun k => O (r k)) (fun k => F (r k)) d :=
  actualZariskiLinePowerSections_subcoverIso O (transitionSections O F) r
    (actualOpenFrameTransition_diagonal O F)
    (fun i j l => actualOpenFrameTransition_cocycle O F i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) h d

private theorem restrictFramedPower_coefficient {ι κ : Type} (O : ι → X.Opens) (F : framesOn M O)
    (r : κ → ι) (h : iSup (fun k => O (r k)) = ⊤) (d : ℕ) (a : framedPower O F d) (k : κ) :
    (restrictFramedPower O F r h d a).val k = a.val (r k) :=
  rfl

private theorem restrictFramedRing_of {ι κ : Type} (O : ι → X.Opens) (F : framesOn M O)
    (r : κ → ι) (h : iSup (fun k => O (r k)) = ⊤) (d : ℕ) (a : framedPower O F d) :
    restrictFramedRing O F r h (DirectSum.of (framedPower O F) d a) =
      DirectSum.of (framedPower (fun k => O (r k)) (fun k => F (r k))) d
        (restrictFramedPower O F r h d a) :=
  actualZariskiLineSectionRing_subcoverHom_of O (transitionSections O F) r d a

private def transitionPowerCongr {ι : Type} {O : ι → X.Opens}
    {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v) (d : ℕ) :
    actualZariskiLinePowerSections O u d ≃ₗ[Γ(X, ⊤)] actualZariskiLinePowerSections O v d := by
  subst v
  exact LinearEquiv.refl _ _

private theorem transitionPowerCongr_coefficient {ι : Type} {O : ι → X.Opens}
    {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v) (d : ℕ)
    (a : actualZariskiLinePowerSections O u d) (i : ι) :
    (transitionPowerCongr h d a).val i = a.val i := by
  subst v
  rfl

private theorem transitionRingCongr_of {ι : Type} {O : ι → X.Opens}
    {u v : ∀ i j, Γ(X, O i ⊓ O j)} (h : u = v) (d : ℕ)
    (a : actualZariskiLinePowerSections O u d) :
    transitionRingCongr h (DirectSum.of (actualZariskiLinePowerSections O u) d a) =
      DirectSum.of (actualZariskiLinePowerSections O v) d (transitionPowerCongr h d a) := by
  subst v
  rfl

/-- Compare the actual global sections of one power under a sheaf
isomorphism and any two genuine covering collections of frames. -/
def actualRankOnePowerSections_isoOfSheafIso (hO : iSup O = ⊤) (hP : iSup P = ⊤) (d : ℕ) :
    framedPower O F d ≃ₗ[Γ(X, ⊤)] framedPower P G d :=
  (restrictFramedPower (unionOpens O P) (unionFrames O F P G e) Sum.inl hO d).symm.trans
    ((restrictFramedPower (unionOpens O P) (unionFrames O F P G e) Sum.inr hP d).trans
      (transitionPowerCongr (transportedTransition_eq P G e) d))

/-- The section-ring comparison acts on homogeneous summands through
the actual power-section map of the same sheaf isomorphism. -/
theorem actualRankOneSectionRing_isoOfSheafIso_of (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (d : ℕ) (a : framedPower O F d) :
    actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP (DirectSum.of (framedPower O F) d a) =
      DirectSum.of (framedPower P G) d
        (actualRankOnePowerSections_isoOfSheafIso O F P G e hO hP d a) := by
  let T := unionOpens O P
  let E := unionFrames O F P G e
  let eO := restrictFramedRing T E Sum.inl hO
  let eP := restrictFramedRing T E Sum.inr hP
  let dO := restrictFramedPower T E Sum.inl hO d
  let dP := restrictFramedPower T E Sum.inr hP d
  let t := transportedTransition_eq P G e
  have hO' := restrictFramedRing_of T E Sum.inl hO d (dO.symm a)
  change eO (DirectSum.of (framedPower T E) d (dO.symm a)) =
    DirectSum.of (framedPower O F) d (dO (dO.symm a)) at hO'
  rw [dO.apply_symm_apply] at hO'
  have hO'' := (congrArg eO.symm hO').symm
  rw [eO.symm_apply_apply] at hO''
  change transitionRingCongr t (eP (eO.symm (DirectSum.of (framedPower O F) d a))) =
    DirectSum.of (framedPower P G) d (transitionPowerCongr t d (dP (dO.symm a)))
  have hP' := restrictFramedRing_of T E Sum.inr hP d (dO.symm a)
  change eP (DirectSum.of (framedPower T E) d (dO.symm a)) =
    DirectSum.of (framedPower P (fun j => frameThroughIso e (G j))) d (dP (dO.symm a)) at hP'
  rw [hO'', hP', transitionRingCongr_of]

private abbrev ringRestriction {V W : X.Opens} (h : W ≤ V) : Γ(X, V) →+* Γ(X, W) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem ringRestriction_comp {U V W : X.Opens} (h : V ≤ U) (l : W ≤ V)
    (s : Γ(X, U)) :
    ringRestriction l (ringRestriction h s) = ringRestriction (l.trans h) s := by
  change X.presheaf.map (homOfLE l).op (X.presheaf.map (homOfLE h).op s) =
    X.presheaf.map (homOfLE (l.trans h)).op s
  rw [← X.presheaf.map_comp_apply]
  rfl

private abbrev coefficientOn {ι : Type} {O : ι → X.Opens} {u : ∀ i j, Γ(X, O i ⊓ O j)}
    {d : ℕ} (a : actualZariskiLinePowerSections O u d) (i : ι) {W : X.Opens}
    (h : W ≤ O i) : Γ(X, W) :=
  ringRestriction (le_inf le_top h) (a.val i)

private theorem coefficientOn_transition {ι : Type} {O : ι → X.Opens}
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {d : ℕ} (a : actualZariskiLinePowerSections O u d)
    (i j : ι) {W : X.Opens} (hi : W ≤ O i) (hj : W ≤ O j) :
    coefficientOn a i hi = ringRestriction (le_inf hi hj) (u i j) ^ d * coefficientOn a j hj := by
  let l : W ≤ ⊤ ⊓ (O i ⊓ O j) := le_inf le_top (le_inf hi hj)
  have h := congrArg (ringRestriction l) (a.property i j)
  change ringRestriction l (ringRestriction (inf_le_inf_left _ inf_le_left) (a.val i)) =
    ringRestriction l ((ringRestriction inf_le_right (u i j ^ d)) *
      ringRestriction (inf_le_inf_left _ inf_le_right) (a.val j)) at h
  simpa only [map_mul, map_pow, ringRestriction_comp] using h

/-- On a common subopen the two actual coordinates of a transported
homogeneous section differ by the powered original frame transition. -/
theorem actualRankOnePowerSections_isoOfSheafIso_overlap
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) {d : ℕ} (x : framedPower O F d)
    (i : ι) (j : κ) {W : X.Opens} (hi : W ≤ O i) (hj : W ≤ P j) :
    coefficientOn x i hi =
      ringRestriction (le_inf hi hj)
        (transitionSections (unionOpens O P) (unionFrames O F P G e) (.inl i) (.inr j)) ^ d *
      coefficientOn (actualRankOnePowerSections_isoOfSheafIso O F P G e hO hP d x) j hj := by
  let Q := unionOpens O P
  let A := unionFrames O F P G e
  let dO := restrictFramedPower Q A Sum.inl hO d
  let dP := restrictFramedPower Q A Sum.inr hP d
  let c := transitionPowerCongr (transportedTransition_eq P G e) d
  let s := dO.symm x
  have hs : s.val (.inl i) = x.val i := by
    have h := restrictFramedPower_coefficient Q A Sum.inl hO d s i
    change (dO (dO.symm x)).val i = _ at h
    rw [dO.apply_symm_apply] at h
    exact h.symm
  have ht : s.val (.inr j) = (c (dP s)).val j := by
    have hc := transitionPowerCongr_coefficient (transportedTransition_eq P G e) d (dP s) j
    exact (restrictFramedPower_coefficient Q A Sum.inr hP d s j).symm.trans hc.symm
  have h := coefficientOn_transition s (.inl i) (.inr j) hi hj
  change ringRestriction (le_inf le_top hi) (s.val (.inl i)) =
    ringRestriction (le_inf hi hj) (transitionSections Q A (.inl i) (.inr j)) ^ d *
      ringRestriction (le_inf le_top hj) (s.val (.inr j)) at h
  rw [hs, ht] at h
  exact h

section Composition

variable {K : X.Modules} {ν : Type} (Q : ν → X.Opens) (H : framesOn K Q) (c : N ≅ K)

private theorem frameThroughIso_comp {V : X.Opens} (J : K.over V ≅ UnitOn V) :
    frameThroughIso e (frameThroughIso c J) = frameThroughIso (e ≪≫ c) J := by
  unfold frameThroughIso
  rw [Functor.mapIso_trans, Iso.trans_assoc]

set_option maxHeartbeats 650000 in
-- Compare all three transitions on a single genuine common open of the frames.
/-- On any common subopen the two sequential sheaf comparisons have
the same coefficient as the original composite comparison. -/
theorem actualRankOnePowerSections_isoOfSheafIso_comp
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hQ : iSup Q = ⊤) (d : ℕ)
    (x : framedPower O F d) :
    actualRankOnePowerSections_isoOfSheafIso P G Q H c hP hQ d
        (actualRankOnePowerSections_isoOfSheafIso O F P G e hO hP d x) =
      actualRankOnePowerSections_isoOfSheafIso O F Q H (e ≪≫ c) hO hQ d x := by
  let y := actualRankOnePowerSections_isoOfSheafIso O F P G e hO hP d x
  let z := actualRankOnePowerSections_isoOfSheafIso P G Q H c hP hQ d y
  let z' := actualRankOnePowerSections_isoOfSheafIso O F Q H (e ≪≫ c) hO hQ d x
  change z = z'
  apply Subtype.ext
  funext k
  let V (ij : ι × κ) := O ij.1 ⊓ (P ij.2 ⊓ Q k)
  have hCover : (⊤ : X.Opens) ⊓ Q k ≤ iSup V := by
    intro x hx
    have hxO : x ∈ iSup O := by rw [hO]; trivial
    have hxP : x ∈ iSup P := by rw [hP]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxO
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hxP
    exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj, hx.2⟩
  apply X.sheaf.eq_of_locally_eq' V _
    (fun ij => homOfLE (le_inf le_top (inf_le_right.trans inf_le_right))) hCover
  rintro ⟨i, j⟩
  let W := V (i, j)
  let hi : W ≤ O i := inf_le_left
  let hj : W ≤ P j := inf_le_right.trans inf_le_left
  let hk : W ≤ Q k := inf_le_right.trans inf_le_right
  let U₁ := unionOpens O P
  let E₁ := unionFrames O F P G e
  let U₂ := unionOpens P Q
  let E₂ := unionFrames P G Q H c
  let U₀ := unionOpens O Q
  let E₀ := unionFrames O F Q H (e ≪≫ c)
  let t₁ := transitionSections U₁ E₁ (.inl i) (.inr j)
  let t₂ := transitionSections U₂ E₂ (.inl j) (.inr k)
  let t₀ := transitionSections U₀ E₀ (.inl i) (.inr k)
  let r₁ := ringRestriction (le_inf hi hj) t₁
  let r₂ := ringRestriction (le_inf hj hk) t₂
  let r₀ := ringRestriction (le_inf hi hk) t₀
  have h₁ : coefficientOn x i hi = r₁ ^ d * coefficientOn y j hj :=
    actualRankOnePowerSections_isoOfSheafIso_overlap O F P G e hO hP x i j hi hj
  have h₂ : coefficientOn y j hj = r₂ ^ d * coefficientOn z k hk :=
    actualRankOnePowerSections_isoOfSheafIso_overlap P G Q H c hP hQ y j k hj hk
  have h₀ : coefficientOn x i hi = r₀ ^ d * coefficientOn z' k hk :=
    actualRankOnePowerSections_isoOfSheafIso_overlap O F Q H (e ≪≫ c) hO hQ x i k hi hk
  let T := unionOpens O U₂
  let A := unionFrames O F U₂ E₂ e
  have ht₂ : transitionSections T A (.inr (.inl j)) (.inr (.inr k)) = t₂ :=
    congrArg Units.val (frameThroughIso_transition_eq e U₂ E₂ (.inl j) (.inr k))
  have ht₀ : transitionSections T A (.inl i) (.inr (.inr k)) = t₀ := by
    dsimp only [transitionSections, actualOpenFrameTransition, T, A, U₂, E₂,
      unionOpens, unionFrames, Sum.elim_inl, Sum.elim_inr, t₀, U₀, E₀]
    rw [frameThroughIso_comp e c (H k)]
  have ht := actualOpenFrameTransition_cocycle T A (.inl i) (.inr (.inl j)) (.inr (.inr k))
    hi hj hk
  change r₁ * ringRestriction (le_inf hj hk) (transitionSections T A
      (.inr (.inl j)) (.inr (.inr k))) =
    ringRestriction (le_inf hi hk) (transitionSections T A (.inl i) (.inr (.inr k))) at ht
  rw [ht₂, ht₀] at ht
  have hu : IsUnit (r₀ ^ d) :=
    ((actualOpenFrameTransition U₀ E₀ (.inl i) (.inr k)).isUnit.map
      (ringRestriction (le_inf hi hk))).pow d
  change coefficientOn z k hk = coefficientOn z' k hk
  apply hu.mul_right_injective
  calc
    _ = (r₁ ^ d * r₂ ^ d) * coefficientOn z k hk := by rw [← mul_pow, ht]
    _ = r₁ ^ d * coefficientOn y j hj := by rw [mul_assoc, ← h₂]
    _ = coefficientOn x i hi := h₁.symm
    _ = _ := h₀

/-- The graded section-ring isomorphism is functorial for composable
isomorphisms of the actual rank-one sheaves and arbitrary frame atlases. -/
theorem actualRankOneSectionRing_isoOfSheafIso_comp
    (hO : iSup O = ⊤) (hP : iSup P = ⊤) (hQ : iSup Q = ⊤) :
    (actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP).trans
      (actualRankOneSectionRing_isoOfSheafIso P G Q H c hP hQ) =
    actualRankOneSectionRing_isoOfSheafIso O F Q H (e ≪≫ c) hO hQ := by
  apply AlgEquiv.ext
  intro x
  change actualRankOneSectionRing_isoOfSheafIso P G Q H c hP hQ
      (actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP x) =
    actualRankOneSectionRing_isoOfSheafIso O F Q H (e ≪≫ c) hO hQ x
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp only [map_zero]
  · intro d a
    rw [actualRankOneSectionRing_isoOfSheafIso_of, actualRankOneSectionRing_isoOfSheafIso_of,
      actualRankOneSectionRing_isoOfSheafIso_of,
      actualRankOnePowerSections_isoOfSheafIso_comp O F P G e Q H c hO hP hQ]
  · intro a b ha hb
    simp only [map_add, ha, hb]

end Composition

section Subcover

variable (r : κ → ι) (hO : iSup O = ⊤) (h : (⨆ j, O (r j)) = ⊤)

private abbrev subOpens (j : κ) := O (r j)
private abbrev subFrames (j : κ) := F (r j)

private theorem frameThroughIso_refl {V : X.Opens} (E : M.over V ≅ UnitOn V) :
    frameThroughIso (Iso.refl M) E = E := by
  rw [frameThroughIso, Functor.mapIso_refl, Iso.refl_trans]

private theorem identitySubcoverPower (d : ℕ) (x : framedPower O F d) :
    actualRankOnePowerSections_isoOfSheafIso O F (subOpens O r) (subFrames O F r)
      (Iso.refl M) hO h d x =
    actualZariskiLinePowerSections_subcover O (transitionSections O F) r d x := by
  apply Subtype.ext
  funext j
  let W := (⊤ : X.Opens) ⊓ O (r j)
  let hW : W ≤ O (r j) := inf_le_right
  let P := subOpens O r
  let G := subFrames O F r
  let J := unionOpens O P
  let E := unionFrames O F P G (Iso.refl M)
  let y := actualRankOnePowerSections_isoOfSheafIso O F P G (Iso.refl M) hO h d x
  let t := (actualOpenFrameSections (F (r j)) hW).symm (1 : Γ(X, W))
  have ht : actualOpenFrameSections (F (r j)) hW t = 1 :=
    (actualOpenFrameSections (F (r j)) hW).apply_symm_apply 1
  have hC := actualOpenFrameTransition_sections J E (i := .inl (r j)) (j := .inr j) hW hW t
  change actualOpenFrameSections (F (r j)) hW t =
    ringRestriction (le_inf hW hW) (transitionSections J E (.inl (r j)) (.inr j)) *
      actualOpenFrameSections (frameThroughIso (Iso.refl M) (F (r j))) hW t at hC
  rw [frameThroughIso_refl, ht, mul_one] at hC
  have hC' := actualRankOnePowerSections_isoOfSheafIso_overlap O F P G (Iso.refl M) hO h
    x (r j) j (W := W) hW hW
  have hR : ringRestriction (le_inf le_top hW) = RingHom.id Γ(X, W) := by
    change (X.presheaf.map ((𝟙 W).op)).hom = RingHom.id Γ(X, W)
    rw [op_id, X.presheaf.map_id]
    rfl
  change ringRestriction (le_inf le_top hW) (x.val (r j)) =
    ringRestriction (le_inf hW hW) (transitionSections J E (.inl (r j)) (.inr j)) ^ d *
      ringRestriction (le_inf le_top hW) (y.val j) at hC'
  rw [hC.symm, one_pow, one_mul, hR] at hC'
  exact hC'.symm

/-- Comparing an actual line with itself in a covering subfamily of its
original frames is precisely the original projection of section tuples. -/
theorem actualRankOneSectionRing_isoOfSheafIso_subcover :
    (actualRankOneSectionRing_isoOfSheafIso O F (subOpens O r) (subFrames O F r)
      (Iso.refl M) hO h).toRingEquiv.toRingHom =
    actualZariskiLineSectionRing_subcoverHom O (transitionSections O F) r := by
  apply DirectSum.ringHom_ext
  intro d x
  change actualRankOneSectionRing_isoOfSheafIso O F (subOpens O r) (subFrames O F r)
      (Iso.refl M) hO h (DirectSum.of (framedPower O F) d x) =
    actualZariskiLineSectionRing_subcoverHom O (transitionSections O F) r
      (DirectSum.of (framedPower O F) d x)
  rw [actualRankOneSectionRing_isoOfSheafIso_of, actualZariskiLineSectionRing_subcoverHom_of]
  exact congrArg (DirectSum.of _ d) (identitySubcoverPower O F r hO h d x)

end Subcover

section ProjectiveNaturality

private theorem transitionRingCongr_comparison {J : Type} {W : J → X.Opens}
    {u v : ∀ i j, Γ(X, W i ⊓ W j)} (h : u = v)
    (hu : ∀ i j, IsUnit (u i j)) (hv : ∀ i j, IsUnit (v i j))
    (hU : actualZariskiLineSectionProj_hasPositiveCover W u)
    (hV : actualZariskiLineSectionProj_hasPositiveCover W v) :
    actualZariskiLineSectionProj_comparison W u hu hU ≫
      (projectiveIsoOfDegreeAgreement (transitionRingCongr h).toRingEquiv
        (transitionRingCongr_mem_grade h)).hom =
    actualZariskiLineSectionProj_comparison W v hv hV := by
  subst v
  change actualZariskiLineSectionProj_comparison W u hu hU ≫
    (projectiveIsoOfDegreeAgreement (RingEquiv.refl _) (fun _ _ => Iff.rfl)).hom = _
  rw [projectiveIsoOfDegreeAgreement_refl, Iso.refl_hom, Category.comp_id]

private theorem positiveCover_afterSubcover {J L : Type}
    (W : J → X.Opens) (E : framesOn M W) (r : L → J)
    (hr : iSup (fun j => W (r j)) = ⊤)
    (hc : actualZariskiLineSectionProj_hasPositiveCover
      (fun j => W (r j)) (transitionSections (fun j => W (r j)) (fun j => E (r j)))) :
    actualZariskiLineSectionProj_hasPositiveCover W (transitionSections W E) :=
  actualZariskiLineSectionProj_hasPositiveCover_of_subcover W (transitionSections W E) r
    (actualOpenFrameTransition_diagonal W E)
    (fun i j l => actualOpenFrameTransition_cocycle W E i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) hr hc

private theorem comparison_subcoverFrames {J L : Type}
    (W : J → X.Opens) (E : framesOn M W) (r : L → J)
    (hr : iSup (fun j => W (r j)) = ⊤)
    (hC : actualZariskiLineSectionProj_hasPositiveCover W (transitionSections W E))
    (hR : actualZariskiLineSectionProj_hasPositiveCover
      (fun j => W (r j)) (transitionSections (fun j => W (r j)) (fun j => E (r j)))) :
    actualZariskiLineSectionProj_comparison (fun j => W (r j))
        (transitionSections (fun j => W (r j)) (fun j => E (r j)))
        (fun i j => (actualOpenFrameTransition W E (r i) (r j)).isUnit) hR ≫
      (projectiveIsoOfDegreeAgreement (restrictFramedRing W E r hr).toRingEquiv
        (restrictFramedRing_mem_grade W E r hr)).inv =
    actualZariskiLineSectionProj_comparison W (transitionSections W E)
      (fun i j => (actualOpenFrameTransition W E i j).isUnit) hC :=
  actualZariskiLineSectionProj_comparison_subcover W (transitionSections W E) r
    (actualOpenFrameTransition_diagonal W E)
    (fun i j l => actualOpenFrameTransition_cocycle W E i j l inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) hr
    (fun i j => (actualOpenFrameTransition W E i j).isUnit) hC

set_option maxHeartbeats 1150000 in
-- The two exact graded restrictions come from the joint original frame cover.
/-- Comparing actual section Proj coordinates for an isomorphism of the
original rank-one line preserves the actual map from the original scheme. -/
theorem actualRankOneSectionProj_comparison_isoOfSheafIso
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (hC : actualZariskiLineSectionProj_hasPositiveCover O (transitionSections O F))
    (hD : actualZariskiLineSectionProj_hasPositiveCover P (transitionSections P G)) :
    actualZariskiLineSectionProj_comparison P (transitionSections P G)
        (fun i j => (actualOpenFrameTransition P G i j).isUnit) hD ≫
      (projectiveIsoOfDegreeAgreement
        (actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP).toRingEquiv
        (actualRankOneSectionRing_isoOfSheafIso_mem_grade O F P G e hO hP)).inv =
    actualZariskiLineSectionProj_comparison O (transitionSections O F)
      (fun i j => (actualOpenFrameTransition O F i j).isUnit) hC := by
  let W := unionOpens O P
  let E := unionFrames O F P G e
  let F' := fun j => frameThroughIso e (G j)
  let h := transportedTransition_eq P G e
  let hJ := positiveCover_afterSubcover W E Sum.inl hO hC
  let hD' : actualZariskiLineSectionProj_hasPositiveCover P (transitionSections P F') :=
    h.symm ▸ hD
  let a := restrictFramedRing W E Sum.inl hO
  let b := restrictFramedRing W E Sum.inr hP
  let c := transitionRingCongr h
  let ha := restrictFramedRing_mem_grade W E Sum.inl hO
  let hb := restrictFramedRing_mem_grade W E Sum.inr hP
  let hc := transitionRingCongr_mem_grade h
  let I := projectiveIsoOfDegreeAgreement a.toRingEquiv ha
  let J := projectiveIsoOfDegreeAgreement b.toRingEquiv hb
  let K := projectiveIsoOfDegreeAgreement c.toRingEquiv hc
  let Q := projectiveIsoOfDegreeAgreement
    (actualRankOneSectionRing_isoOfSheafIso O F P G e hO hP).toRingEquiv
    (actualRankOneSectionRing_isoOfSheafIso_mem_grade O F P G e hO hP)
  let C := actualZariskiLineSectionProj_comparison O (transitionSections O F)
    (fun i j => (actualOpenFrameTransition O F i j).isUnit) hC
  let D := actualZariskiLineSectionProj_comparison P (transitionSections P G)
    (fun i j => (actualOpenFrameTransition P G i j).isUnit) hD
  let D' := actualZariskiLineSectionProj_comparison P (transitionSections P F')
    (fun i j => (actualOpenFrameTransition P F' i j).isUnit) hD'
  let Z := actualZariskiLineSectionProj_comparison W (transitionSections W E)
    (fun i j => (actualOpenFrameTransition W E i j).isUnit) hJ
  have h₁ : C ≫ I.inv = Z := comparison_subcoverFrames W E Sum.inl hO hJ hC
  have h₂ : D' ≫ J.inv = Z := comparison_subcoverFrames W E Sum.inr hP hJ hD'
  have h₃ : D' ≫ K.hom = D :=
    transitionRingCongr_comparison h _ _ hD' hD
  have ha' (n x) : a.symm x ∈ framedGrade W E n ↔ x ∈ framedGrade O F n := by
    have he := ha n (a.symm x)
    change a (a.symm x) ∈ framedGrade O F n ↔ a.symm x ∈ framedGrade W E n at he
    rw [a.apply_symm_apply] at he
    exact he.symm
  have hQ : Q = I.symm ≪≫ J ≪≫ K := by
    have hOuter := projectiveIsoOfDegreeAgreement_trans
      a.toRingEquiv.symm (b.toRingEquiv.trans c.toRingEquiv) ha'
      (fun n x => (hc n (b x)).trans (hb n x))
    have hLeft := projectiveIsoOfDegreeAgreement_symm a.toRingEquiv ha ha'
    have hRight := projectiveIsoOfDegreeAgreement_trans b.toRingEquiv c.toRingEquiv hb hc
    exact hOuter.trans (congrArg₂ (· ≪≫ ·) hLeft hRight)
  change D ≫ Q.inv = C
  rw [hQ, ← h₃]
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc D', h₂, ← h₁, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ProjectiveNaturality

end WP.AlgebraicGeometry
