import Papers.WP.Proof.Topology.PlanarRelativeJordanChange

/-! Glue the entire closed cylinders to the same compact-core map, with
the actual attaching circles and their prescribed angular identifications. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped Topology

namespace WP.Topology
open PlanarRelativeJordanChange (glue_closed_homeomorphs)

universe u v w
variable {ι : Type u} {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed exterior pieces, recorded together with their actual radial
coordinate at the original compact core. -/
structure ClosedCylinderEnds (K : Set X) (A : ι → Type*) [∀ i, TopologicalSpace (A i)] where
  ends : ι → Set X
  closed : ∀ i, IsClosed (ends i)
  disjoint : Pairwise (fun i j => Disjoint (ends i) (ends j))
  covers : K ∪ (⋃ i, ends i) = univ
  chart (i) : ends i ≃ₜ Ici (0 : ℝ) × A i
  zero_iff (i) (x : ends i) : x.val ∈ K ↔ ((chart i) x).1.val = 0

/-- Reindex the same actual exterior sets and charts by a finite marking. -/
def ClosedCylinderEnds.reindex {κ : Type*} {K : Set X} {A : κ → Type*}
    [∀ j, TopologicalSpace (A j)] (S : ClosedCylinderEnds K A) (e : ι ≃ κ) :
    ClosedCylinderEnds K (fun i => A (e i)) where
  ends i := S.ends (e i)
  closed i := S.closed (e i)
  disjoint _ _ h := S.disjoint (fun he => h (e.injective he))
  covers := by
    change K ∪ (⋃ i, S.ends (e i)) = univ
    rw [e.surjective.iUnion_comp S.ends]
    exact S.covers
  chart i := S.chart (e i)
  zero_iff i := S.zero_iff (e i)

variable {K : Set X} {L : Set Y} {A : ι → Type*} {B : ι → Type*}
variable [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
variable (S : ClosedCylinderEnds K A) (T : ClosedCylinderEnds L B)

private def zeroRadius : Ici (0 : ℝ) := ⟨0,by simp⟩

/-- The exact attaching point of an angle, as a point of the same compact core. -/
def ClosedCylinderEnds.attach (i : ι) (a : A i) : K :=
  let x := (S.chart i).symm (zeroRadius,a)
  ⟨x.val,(S.zero_iff i x).mpr (by
    change ((S.chart i) ((S.chart i).symm (zeroRadius,a))).1.val = 0
    rw [(S.chart i).apply_symm_apply]
    rfl)⟩

theorem ClosedCylinderEnds.attach_of_core (i : ι) (x : S.ends i) (hx : x.val ∈ K) :
    S.attach i ((S.chart i) x).2 = ⟨x.val,hx⟩ := by
  have hRad : ((S.chart i) x).1 = zeroRadius := Subtype.ext (by simpa only [zeroRadius] using (S.zero_iff i x).mp hx)
  apply Subtype.ext
  change ((S.chart i).symm (zeroRadius,((S.chart i) x).2)).val = x.val
  rw [← hRad,Prod.mk.eta,(S.chart i).symm_apply_apply]

/-- The full attaching angle circle is exactly the indicated core subset. -/
def ClosedCylinderEnds.attachHomeomorph (i : ι) :
    A i ≃ₜ {p : K // p.val ∈ S.ends i} where
  toFun a := ⟨S.attach i a,((S.chart i).symm (zeroRadius,a)).property⟩
  invFun p := (S.chart i ⟨p.val.val,p.property⟩).2
  left_inv a := by
    change (S.chart i ((S.chart i).symm (zeroRadius,a))).2 = a
    rw [(S.chart i).apply_symm_apply]
  right_inv p := by
    apply Subtype.ext
    exact S.attach_of_core i ⟨p.val.val,p.property⟩ p.val.property
  continuous_toFun := by
    have h : Continuous (fun a => (S.chart i).symm (zeroRadius,a)) :=
      (S.chart i).symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_subtype_val.comp h).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun p : {p : K // p.val ∈ S.ends i} => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((S.chart i).continuous.comp (h.subtype_mk _)).snd

variable (h : K ≃ₜ L) (θ : ∀ i, A i ≃ₜ B i)

/-- The cylinder map extends the angular map at the original radial value. -/
def ClosedCylinderEnds.extendAngle (i : ι) : S.ends i ≃ₜ T.ends i :=
  (S.chart i).trans (((Homeomorph.refl (Ici (0 : ℝ))).prodCongr (θ i)).trans (T.chart i).symm)

private theorem extendAngle_agrees_at_core
    (hAttach : ∀ i a, h (S.attach i a) = T.attach i (θ i a))
    (i : ι) (x : S.ends i) (hx : x.val ∈ K) :
    (S.extendAngle T θ i x).val = (h ⟨x.val,hx⟩).val := by
  have hRad : ((S.chart i) x).1 = zeroRadius := Subtype.ext (by simpa only [zeroRadius] using (S.zero_iff i x).mp hx)
  have hSame := congrArg Subtype.val (hAttach i ((S.chart i) x).2)
  rw [S.attach_of_core i x hx] at hSame
  change ((T.chart i).symm (((S.chart i) x).1,(θ i) ((S.chart i) x).2)).val =
    (h ⟨x.val,hx⟩).val
  rw [hRad]
  exact hSame.symm

private def closedCylinderCover (K : Set X) (S : ClosedCylinderEnds K A) : Option ι → Set X
  | none => K
  | some i => S.ends i

private theorem closedCylinderCover_covers (S : ClosedCylinderEnds K A) :
    (⋃ i, closedCylinderCover K S i) = univ := by
  rw [← S.covers]
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    cases k with
    | none => exact Or.inl hk
    | some i => exact Or.inr (mem_iUnion.mpr ⟨i,hk⟩)
  · rintro (hx | hx)
    · exact mem_iUnion.mpr ⟨none,hx⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨some i,hi⟩

private def closedCylinderHomeomorphFamily :
    ∀ j, closedCylinderCover K S j ≃ₜ closedCylinderCover L T j
  | none => h
  | some i => S.extendAngle T θ i

private theorem closedCylinderHomeomorphFamily_agrees
    (hAttach : ∀ i a, h (S.attach i a) = T.attach i (θ i a))
    (i j : Option ι) (x : X) (hi : x ∈ closedCylinderCover K S i)
    (hj : x ∈ closedCylinderCover K S j) :
    (closedCylinderHomeomorphFamily S T h θ i ⟨x,hi⟩).val =
      (closedCylinderHomeomorphFamily S T h θ j ⟨x,hj⟩).val := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (extendAngle_agrees_at_core S T h θ hAttach j ⟨x,hj⟩ hi).symm
  | some i =>
    cases j with
    | none => exact extendAngle_agrees_at_core S T h θ hAttach i ⟨x,hi⟩ hj
    | some j =>
      by_cases he : i = j
      · subst j
        rfl
      · exact False.elim (Set.disjoint_left.mp (S.disjoint he) hi hj)

/-- Glue the actual core and full closed ends, with the original angular
homeomorphism on each cylinder and exact compatibility at its attaching circle. -/
theorem coreAndClosedCylinders_homeomorph [Finite ι]
    (hK : IsClosed K) (hL : IsClosed L)
    (hAttach : ∀ i a, h (S.attach i a) = T.attach i (θ i a)) :
    ∃ F : X ≃ₜ Y, (∀ x : K, F x = (h x).val) ∧
      (∀ i (x : S.ends i), F x = (S.extendAngle T θ i x).val) := by
  let e := closedCylinderHomeomorphFamily S T h θ
  have hBackward (i : ι) (a : B i) :
      h.symm (T.attach i a) = S.attach i ((θ i).symm a) := by
    apply h.injective
    rw [h.apply_symm_apply,hAttach,(θ i).apply_symm_apply]
  have hRevFamily (i : Option ι) :
      (e i).symm = closedCylinderHomeomorphFamily T S h.symm (fun j => (θ j).symm) i := by
    cases i with
    | none => rfl
    | some i => rfl
  obtain ⟨F,hF⟩ := glue_closed_homeomorphs (closedCylinderCover K S) (closedCylinderCover L T)
    (fun i => by cases i with | none => exact hK | some i => exact S.closed i)
    (fun i => by cases i with | none => exact hL | some i => exact T.closed i)
    (closedCylinderCover_covers S) (closedCylinderCover_covers T) e
    (closedCylinderHomeomorphFamily_agrees S T h θ hAttach)
    (fun i j y hi hj => by
      rw [hRevFamily i,hRevFamily j]
      exact closedCylinderHomeomorphFamily_agrees T S h.symm (fun k => (θ k).symm)
        hBackward i j y hi hj)
  exact ⟨F,fun x => hF none x,fun i x => hF (some i) x⟩

/-- An attaching-set-preserving core map determines its actual angular
maps and extends over the two complete families of ends. -/
theorem coreAndClosedCylinders_homeomorph_matching_attach [Finite ι]
    (hK : IsClosed K) (hL : IsClosed L)
    (h : K ≃ₜ L) (hMatches : ∀ i p, p.val ∈ S.ends i ↔ (h p).val ∈ T.ends i) :
    ∃ (θ : ∀ i, A i ≃ₜ B i) (F : X ≃ₜ Y),
      (∀ x : K, F x = (h x).val) ∧
      (∀ i (x : S.ends i), F x = (S.extendAngle T θ i x).val) := by
  let θ (i : ι) := (S.attachHomeomorph i).trans
    ((h.subtype (hMatches i)).trans (T.attachHomeomorph i).symm)
  have hAttach (i : ι) (a : A i) : h (S.attach i a) = T.attach i (θ i a) := by
    have h := (T.attachHomeomorph i).apply_symm_apply
      ((h.subtype (hMatches i)) (S.attachHomeomorph i a))
    exact (congrArg Subtype.val h).symm
  obtain ⟨F,hF,hEnds⟩ := coreAndClosedCylinders_homeomorph S T h θ hK hL hAttach
  exact ⟨θ,F,hF,hEnds⟩

end WP.Topology
