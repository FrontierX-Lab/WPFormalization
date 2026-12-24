import Mathlib.GroupTheory.QuotientGroup.Basic
import Papers.WP.Proof.AlgebraicGeometry.AffineDerivedH1Vanishing
import Papers.WP.Proof.AlgebraicGeometry.FiniteOpenCoverCechLinearCohomology
import Papers.WP.Proof.AlgebraicGeometry.InjectiveAdditiveSheafFlasque

/-! The native degree-one sheaf cohomology as the quotient of top sections
associated with the actual short exact sequence and its connecting map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {X : TopCat.{u}} [HasExt.{u} (AdditiveSheaves X)]
variable (S : ShortComplex (AdditiveSheaves X)) (hS : S.ShortExact)

/-- The connecting homomorphism on the actual top sections of the quotient. -/
def topSectionConnecting : S.X₃.obj.obj (op ⊤) →+ S.X₁.H 1 :=
  (Sheaf.H.δ hS 0 1 rfl).comp
    (Sheaf.H.equiv₀ S.X₃ (isTerminalTop : IsTerminal (⊤ : Opens X))).symm.toAddMonoidHom

theorem topSectionConnecting_surjective [Injective S.X₂] :
    Function.Surjective (topSectionConnecting S hS) := by
  intro y
  obtain ⟨q, hq⟩ := Sheaf.H.longSequence_exact₁ hS y (Subsingleton.elim _ 0) rfl
  refine ⟨Sheaf.H.equiv₀ S.X₃ (isTerminalTop : IsTerminal (⊤ : Opens X)) q, ?_⟩
  let eQ := Sheaf.H.equiv₀ S.X₃ (isTerminalTop : IsTerminal (⊤ : Opens X))
  change (Sheaf.H.δ hS 0 1 rfl) (eQ.symm (eQ q)) = y
  rw [eQ.symm_apply_apply]
  exact hq

theorem topSectionConnecting_ker :
    (topSectionConnecting S hS).ker = (S.g.hom.app (op ⊤)).hom.range := by
  ext x
  change topSectionConnecting S hS x = 0 ↔
    ∃ y, S.g.hom.app (op ⊤) y = x
  constructor
  · exact Sheaf.H.longSequence_equiv₀_exact₃ hS
      (isTerminalTop : IsTerminal (⊤ : Opens X)) x
  · rintro ⟨y, rfl⟩
    let eI := Sheaf.H.equiv₀ S.X₂ (isTerminalTop : IsTerminal (⊤ : Opens X))
    let eQ := Sheaf.H.equiv₀ S.X₃ (isTerminalTop : IsTerminal (⊤ : Opens X))
    have hy : eQ.symm (S.g.hom.app (op ⊤) y) = Sheaf.H.map S.g 0 (eI.symm y) := by
      apply eQ.injective
      rw [eQ.apply_symm_apply, ← Sheaf.H.equiv₀_naturality]
      rw [eI.apply_symm_apply]
    change (Sheaf.H.δ hS 0 1 rfl) (eQ.symm (S.g.hom.app (op ⊤) y)) = 0
    rw [hy]
    exact congrArg (fun a => a (eI.symm y))
      ((Sheaf.H.longSequence_exact hS 0 1 rfl).zero 1)

/-- The quotient of the actual global sections maps isomorphically to
the Ext-defined first cohomology when the middle sheaf is injective. -/
def topSectionsQuotientAddEquivNativeH1 [Injective S.X₂] :
    (S.X₃.obj.obj (op ⊤) ⧸ (S.g.hom.app (op ⊤)).hom.range) ≃+ S.X₁.H 1 :=
  (QuotientAddGroup.quotientAddEquivOfEq (topSectionConnecting_ker S hS).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (topSectionConnecting S hS)
      (topSectionConnecting_surjective S hS))

end WP.AlgebraicGeometry.AffineH1

/-! A class in the actual Čech group from actual lifts in a short exact
sequence, independent of the chosen local sections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

universe u
variable {X : Scheme.{u}} {n : ℕ}
variable (S : ShortComplex (AdditiveSheaves X)) (U : Fin n → X.Opens)

private abbrev classOfCocycle :
    openCoverOneCocycles S.X₁ U →+ OpenCoverCechH1 S.X₁ U :=
  QuotientAddGroup.mk' (openCoverZeroDifferential S.X₁ U).range

private def HasLocalLifts
    (q : S.X₃.obj.obj (op ⊤)) (c : openCoverOneCocycles S.X₁ U) : Prop :=
  ∃ s : ∀ j, S.X₂.obj.obj (op (U j)),
    (∀ j, S.g.hom.app (op (U j)) (s j) = abRes S.X₃ le_top q) ∧
    ∀ j k (W : X.Opens) (hj : W ≤ U j) (hk : W ≤ U k),
      abRes S.X₂ hj (s j) - abRes S.X₂ hk (s k) =
        S.f.hom.app (op W) (abRes S.X₁ (le_inf hj hk) (c.val j k))

private theorem abRes_self {F : AdditiveSheaves X} {W : X.Opens}
    (a : F.obj.obj (op W)) : abRes F (le_refl W) a = a := by
  change (F.obj.map (homOfLE (le_refl W)).op) a = a
  have h : F.obj.map (homOfLE (le_refl W)).op = 𝟙 (F.obj.obj (op W)) := by
    rw [show (homOfLE (le_refl W)).op = 𝟙 (op W) from Subsingleton.elim _ _,
      F.obj.map_id]
  exact congrArg (fun f => f a) h

private theorem exists_cocycle_localLifts (hS : S.ShortExact)
    (localLift : ∀ j, Function.Surjective (S.g.hom.app (op (U j))))
    (q : S.X₃.obj.obj (op ⊤)) :
    ∃ c : openCoverOneCocycles S.X₁ U, HasLocalLifts S U q c := by
  classical
  have : Mono S.f := hS.mono_f
  choose s hs using fun j => localLift j (abRes S.X₃ le_top q)
  have hz (j k : Fin n) : S.g.hom.app (op (U j ⊓ U k))
      (abRes S.X₂ inf_le_left (s j) - abRes S.X₂ inf_le_right (s k)) = 0 := by
    rw [map_sub, app_abRes, app_abRes, hs j, hs k, abRes_abRes, abRes_abRes, sub_self]
  choose c hc using fun j k => exists_kernel_section S hS (U j ⊓ U k) _ (hz j k)
  have hd (j k : Fin n) (W : X.Opens) (hj : W ≤ U j) (hk : W ≤ U k) :
      abRes S.X₂ hj (s j) - abRes S.X₂ hk (s k) =
        S.f.hom.app (op W) (abRes S.X₁ (le_inf hj hk) (c j k)) := by
    rw [app_abRes, hc j k, map_sub, abRes_abRes, abRes_abRes]
  have cocycle : IsOpenCoverOneCocycle S.X₁ U c := by
    intro j k l W hj hk hl
    apply app_injective S.f W
    rw [map_add, ← hd j k W hj hk, ← hd k l W hk hl, ← hd j l W hj hl]
    abel
  exact ⟨⟨c,cocycle⟩,s,hs,hd⟩

private theorem localLifts_cocycle_class_eq (hS : S.ShortExact)
    {q : S.X₃.obj.obj (op ⊤)} {c d : openCoverOneCocycles S.X₁ U}
    (hc : HasLocalLifts S U q c) (hd : HasLocalLifts S U q d) :
    classOfCocycle S U c = classOfCocycle S U d := by
  classical
  have : Mono S.f := hS.mono_f
  obtain ⟨s,hs,hsd⟩ := hc
  obtain ⟨t,ht,htd⟩ := hd
  have hz (j : Fin n) : S.g.hom.app (op (U j)) (s j - t j) = 0 := by
    rw [map_sub, hs, ht, sub_self]
  choose a ha using fun j => exists_kernel_section S hS (U j) _ (hz j)
  have hex : openCoverZeroDifferential S.X₁ U a = c - d := by
    apply Subtype.ext
    funext j k
    let W := U j ⊓ U k
    apply app_injective S.f W
    change S.f.hom.app (op W) (abRes S.X₁ inf_le_left (a j) - abRes S.X₁ inf_le_right (a k)) =
      S.f.hom.app (op W) (c.val j k - d.val j k)
    have hc' := hsd j k W inf_le_left inf_le_right
    have hd' := htd j k W inf_le_left inf_le_right
    rw [abRes_self] at hc' hd'
    have hMap (m : Fin n) (hm : W ≤ U m) :
        S.f.hom.app (op W) (abRes S.X₁ hm (a m)) =
          abRes S.X₂ hm (s m) - abRes S.X₂ hm (t m) := by
      rw [app_abRes, ha m, map_sub]
    rw [map_sub, map_sub, hMap j inf_le_left, hMap k inf_le_right, ← hc', ← hd']
    abel
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (QuotientAddGroup.eq_zero_iff (c - d)).mpr ⟨a,hex⟩

private theorem localLifts_zero : HasLocalLifts S U 0 0 := by
  refine ⟨fun _ => 0,?_,?_⟩
  · intro j
    simp
  · intro j k W hj hk
    simp

private theorem localLifts_add {p q : S.X₃.obj.obj (op ⊤)}
    {c d : openCoverOneCocycles S.X₁ U} (hp : HasLocalLifts S U p c)
    (hq : HasLocalLifts S U q d) : HasLocalLifts S U (p+q) (c+d) := by
  obtain ⟨s,hs,hsd⟩ := hp
  obtain ⟨t,ht,htd⟩ := hq
  refine ⟨fun j => s j + t j,?_ ,?_⟩
  · intro j
    rw [map_add, hs, ht, map_add]
  · intro j k W hj hk
    change abRes S.X₂ hj (s j + t j) - abRes S.X₂ hk (s k + t k) =
      S.f.hom.app (op W) (abRes S.X₁ (le_inf hj hk) (c.val j k + d.val j k))
    simp only [map_add]
    rw [← hsd j k W hj hk, ← htd j k W hj hk]
    abel

variable (hS : S.ShortExact)
variable (localLift : ∀ j, Function.Surjective (S.g.hom.app (op (U j))))

/-- A quotient section determines the cocycle class of any chosen local lifts. -/
def topSectionsToOpenCoverCechH1 : S.X₃.obj.obj (op ⊤) →+ OpenCoverCechH1 S.X₁ U where
  toFun q := classOfCocycle S U (exists_cocycle_localLifts S U hS localLift q).choose
  map_zero' := by
    rw [← (classOfCocycle S U).map_zero]
    exact localLifts_cocycle_class_eq S U hS
      (exists_cocycle_localLifts S U hS localLift 0).choose_spec (localLifts_zero S U)
  map_add' p q := by
    rw [← (classOfCocycle S U).map_add]
    exact localLifts_cocycle_class_eq S U hS
      (exists_cocycle_localLifts S U hS localLift (p+q)).choose_spec
      (localLifts_add S U (exists_cocycle_localLifts S U hS localLift p).choose_spec
        (exists_cocycle_localLifts S U hS localLift q).choose_spec)

/-- Each Čech class is hit by a quotient section if the middle sheaf
is flasque and the chosen finite family covers the whole space. -/
theorem topSectionsToOpenCoverCechH1_surj [TopCat.Sheaf.IsFlasque S.X₂]
    (hcover : iSup U = ⊤) :
    Function.Surjective (topSectionsToOpenCoverCechH1 S U hS localLift) := by
  intro v
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (openCoverZeroDifferential S.X₁ U).range v
  obtain ⟨q,s,hs,hc⟩ := exists_quotient_section_representing_open_cover_cocycle
    S.f S.g S.zero U hcover c.val c.property
  refine ⟨q,localLifts_cocycle_class_eq S U hS
    (exists_cocycle_localLifts S U hS localLift q).choose_spec ⟨s,hs,hc⟩⟩

/-- A quotient section has zero Čech class exactly when it lifts
globally through the actual middle sheaf. -/
theorem topSectionsToOpenCoverCechH1_ker (hcover : iSup U = ⊤) :
    (topSectionsToOpenCoverCechH1 S U hS localLift).ker =
      (S.g.hom.app (op ⊤)).hom.range := by
  ext q
  change topSectionsToOpenCoverCechH1 S U hS localLift q = 0 ↔
    ∃ y, S.g.hom.app (op ⊤) y = q
  constructor
  · intro hq
    let c := (exists_cocycle_localLifts S U hS localLift q).choose
    obtain ⟨s,hs,hsd⟩ := (exists_cocycle_localLifts S U hS localLift q).choose_spec
    have hclass : classOfCocycle S U c = 0 := hq
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff c).1 hclass
    let v (j : Fin n) := s j - S.f.hom.app (op (U j)) (a j)
    have compat : TopCat.Presheaf.IsCompatible S.X₂.obj U v := by
      intro j k
      let W := U j ⊓ U k
      have ha' := congrArg (fun z : openCoverOneCocycles S.X₁ U => z.val j k) ha
      change abRes S.X₁ inf_le_left (a j) - abRes S.X₁ inf_le_right (a k) = c.val j k at ha'
      have h := hsd j k W inf_le_left inf_le_right
      rw [abRes_self, ← ha', map_sub] at h
      change abRes S.X₂ inf_le_left (v j) = abRes S.X₂ inf_le_right (v k)
      dsimp only [v]
      rw [map_sub, map_sub, ← app_abRes, ← app_abRes]
      apply sub_eq_zero.mp
      calc
        _ = (abRes S.X₂ inf_le_left (s j) - abRes S.X₂ inf_le_right (s k)) -
            (S.f.hom.app (op W) (abRes S.X₁ inf_le_left (a j)) -
              S.f.hom.app (op W) (abRes S.X₁ inf_le_right (a k))) := by abel
        _ = 0 := sub_eq_zero.mpr h
    obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' S.X₂ U ⊤
      (fun _ => homOfLE le_top) (by rw [hcover]) v compat
    change ∀ j, abRes S.X₂ le_top t = v j at ht
    have hv (j : Fin n) : S.g.hom.app (op (U j)) (v j) = abRes S.X₃ le_top q := by
      have hz : S.g.hom.app (op (U j)) (S.f.hom.app (op (U j)) (a j)) = 0 :=
        congrArg (fun f => f.hom.app (op (U j)) (a j)) S.zero
      dsimp only [v]
      rw [map_sub, hs j, hz, sub_zero]
    refine ⟨t,?_⟩
    apply TopCat.Presheaf.IsSheaf.section_ext S.X₃.property
    intro x _
    have hx : x ∈ iSup U := by rw [hcover]; trivial
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
    refine ⟨U j,le_top,hj,?_⟩
    change abRes S.X₃ le_top (S.g.hom.app (op ⊤) t) = abRes S.X₃ le_top q
    rw [← app_abRes, ht j, hv j]
  · rintro ⟨y,rfl⟩
    let q := S.g.hom.app (op ⊤) y
    have hz : HasLocalLifts S U q 0 := by
      refine ⟨fun j => abRes S.X₂ le_top y,?_ ,?_⟩
      · intro j
        exact app_abRes S.g (show U j ≤ ⊤ from le_top) y
      · intro j k W hj hk
        simp only [abRes_abRes, sub_self, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero]
    exact (localLifts_cocycle_class_eq S U hS
      (exists_cocycle_localLifts S U hS localLift q).choose_spec hz).trans
        ((classOfCocycle S U).map_zero)

variable [HasExt.{u} (AdditiveSheaves X)]

/-- The actual Čech cohomology of the cover is additively isomorphic to the
native first sheaf cohomology when the middle sheaf is injective and local
lifting holds. -/
def openCoverCechH1AddEquivNativeH1 [Injective S.X₂] (hcover : iSup U = ⊤) :
    OpenCoverCechH1 S.X₁ U ≃+ S.X₁.H 1 := by
  have : TopCat.Sheaf.IsFlasque S.X₂ := additive_sheaf_isFlasque_of_injective S.X₂
  let e := QuotientAddGroup.quotientKerEquivOfSurjective
    (topSectionsToOpenCoverCechH1 S U hS localLift)
    (topSectionsToOpenCoverCechH1_surj S U hS localLift hcover)
  have hker := topSectionsToOpenCoverCechH1_ker S U hS localLift hcover
  exact e.symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).trans (topSectionsQuotientAddEquivNativeH1 S hS))

/-- The additive Čech comparison for every actual finite affine cover
of a scheme, with the literal structure sheaf on its real open sets. -/
def finiteAffineCoverCechAddEquivStructureH1
    (R : Fin n → CommRingCat.{u}) (f : ∀ j, Spec (R j) ⟶ X)
    [∀ j, IsOpenImmersion (f j)] (hcover : (⨆ j, (f j).opensRange) = ⊤) :
    letI := ProjectiveH1.structureHasExt X
    OpenCoverCechH1 (ProjectiveH1.structureAb X) (fun j => (f j).opensRange) ≃+
      (ProjectiveH1.structureAb X).H 1 := by
  let := ProjectiveH1.structureHasExt X
  let F := ProjectiveH1.structureAb X
  let i : F ⟶ Injective.under F := Injective.ι F
  let p := cokernel.π i
  let w := cokernel.condition i
  let T := ShortComplex.mk i p w
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel i }
  have hLocal (j : Fin n) : Function.Surjective (p.hom.app (op (f j).opensRange)) := by
    rw [← Scheme.Hom.image_top_eq_opensRange (f j)]
    exact ProjectiveH1.affineChart_surjective (f j) i p w hT
  exact openCoverCechH1AddEquivNativeH1 T (fun j => (f j).opensRange) hT hLocal hcover

section Naturality

variable {S T : ShortComplex (AdditiveSheaves X)} (m : S ⟶ T)

omit [HasExt.{u} (AdditiveSheaves X)] in
private theorem localLifts_map
    {q : S.X₃.obj.obj (op ⊤)} {c : openCoverOneCocycles S.X₁ U}
    (hc : HasLocalLifts S U q c) :
    HasLocalLifts T U (m.τ₃.hom.app (op ⊤) q) (openCoverOneCocyclesMap U m.τ₁ c) := by
  obtain ⟨s, hs, hd⟩ := hc
  refine ⟨fun j => m.τ₂.hom.app (op (U j)) (s j), ?_, ?_⟩
  · intro j
    have hm := congrArg (fun a : S.X₂ ⟶ T.X₃ => a.hom.app (op (U j)) (s j)) m.comm₂₃
    change T.g.hom.app (op (U j)) (m.τ₂.hom.app (op (U j)) (s j)) =
      m.τ₃.hom.app (op (U j)) (S.g.hom.app (op (U j)) (s j)) at hm
    rw [hm, hs, app_abRes]
  · intro j k W hj hk
    change abRes T.X₂ hj (m.τ₂.hom.app (op (U j)) (s j)) -
      abRes T.X₂ hk (m.τ₂.hom.app (op (U k)) (s k)) =
        T.f.hom.app (op W) (abRes T.X₁ (le_inf hj hk)
          (m.τ₁.hom.app (op (U j ⊓ U k)) (c.val j k)))
    rw [← app_abRes, ← app_abRes, ← map_sub, hd, ← app_abRes]
    have hm := congrArg
      (fun a : S.X₁ ⟶ T.X₂ => a.hom.app (op W) (abRes S.X₁ (le_inf hj hk) (c.val j k)))
      m.comm₁₂
    exact hm.symm

variable (hS : S.ShortExact) (hT : T.ShortExact)
variable (liftS : ∀ j, Function.Surjective (S.g.hom.app (op (U j))))
variable (liftT : ∀ j, Function.Surjective (T.g.hom.app (op (U j))))

omit [HasExt.{u} (AdditiveSheaves X)] in
/-- The Čech connecting class commutes with a map of actual short exact sequences. -/
theorem topSectionsToOpenCoverCechH1_naturality (q : S.X₃.obj.obj (op ⊤)) :
    topSectionsToOpenCoverCechH1 T U hT liftT (m.τ₃.hom.app (op ⊤) q) =
      openCoverCechH1Map U m.τ₁ (topSectionsToOpenCoverCechH1 S U hS liftS q) := by
  let c := exists_cocycle_localLifts S U hS liftS q
  let d := exists_cocycle_localLifts T U hT liftT (m.τ₃.hom.app (op ⊤) q)
  change classOfCocycle T U d.choose = classOfCocycle T U (openCoverOneCocyclesMap U m.τ₁ c.choose)
  exact localLifts_cocycle_class_eq T U hT d.choose_spec (localLifts_map U m c.choose_spec)

/-- The Čech comparison sends the class of actual local lifts to the native connecting class. -/
theorem openCoverCechH1AddEquivNativeH1_connecting [Injective S.X₂]
    (hcover : iSup U = ⊤) (q : S.X₃.obj.obj (op ⊤)) :
    openCoverCechH1AddEquivNativeH1 S U hS liftS hcover
      (topSectionsToOpenCoverCechH1 S U hS liftS q) = topSectionConnecting S hS q := by
  have : TopCat.Sheaf.IsFlasque S.X₂ := additive_sheaf_isFlasque_of_injective S.X₂
  unfold openCoverCechH1AddEquivNativeH1
  let e := QuotientAddGroup.quotientKerEquivOfSurjective
    (topSectionsToOpenCoverCechH1 S U hS liftS)
    (topSectionsToOpenCoverCechH1_surj S U hS liftS hcover)
  let v : S.X₃.obj.obj (op ⊤) ⧸ (topSectionsToOpenCoverCechH1 S U hS liftS).ker :=
    QuotientAddGroup.mk q
  change topSectionsQuotientAddEquivNativeH1 S hS
    (QuotientAddGroup.quotientAddEquivOfEq
      (topSectionsToOpenCoverCechH1_ker S U hS liftS hcover) (e.symm (e v))) = _
  rw [e.symm_apply_apply]
  rfl

/-- The original native cohomology comparison commutes with maps of resolutions. -/
theorem openCoverCechH1AddEquivNativeH1_naturality [Injective S.X₂] [Injective T.X₂]
    (hcover : iSup U = ⊤) (a : OpenCoverCechH1 S.X₁ U) :
    openCoverCechH1AddEquivNativeH1 T U hT liftT hcover (openCoverCechH1Map U m.τ₁ a) =
      Sheaf.H.map m.τ₁ 1 (openCoverCechH1AddEquivNativeH1 S U hS liftS hcover a) := by
  have : TopCat.Sheaf.IsFlasque S.X₂ := additive_sheaf_isFlasque_of_injective S.X₂
  obtain ⟨q,rfl⟩ := topSectionsToOpenCoverCechH1_surj S U hS liftS hcover a
  rw [← topSectionsToOpenCoverCechH1_naturality U m hS hT liftS liftT,
    openCoverCechH1AddEquivNativeH1_connecting, openCoverCechH1AddEquivNativeH1_connecting]
  let hTop : IsTerminal (⊤ : Opens X) := isTerminalTop
  change (Sheaf.H.δ hT 0 1 rfl) ((Sheaf.H.equiv₀ T.X₃ hTop).symm (m.τ₃.hom.app (op ⊤) q)) =
    Sheaf.H.map m.τ₁ 1 ((Sheaf.H.δ hS 0 1 rfl) ((Sheaf.H.equiv₀ S.X₃ hTop).symm q))
  rw [← Sheaf.H.equiv₀_symm_naturality _ m.τ₃, Sheaf.H.δ_naturality]

end Naturality

section AffineNaturality

private abbrev injectiveCokernelResolution (F : AdditiveSheaves X) :
    ShortComplex (AdditiveSheaves X) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition (Injective.ι F))

private def liftInjectiveCokernelResolution {F : AdditiveSheaves X} (φ : F ⟶ F) :
    injectiveCokernelResolution F ⟶ injectiveCokernelResolution F := by
  let i := Injective.ι F
  let j := Injective.factorThru (φ ≫ i) i
  have h : i ≫ j = φ ≫ i := Injective.comp_factorThru (φ ≫ i) i
  exact ⟨φ, j, cokernel.map i i φ j h, h.symm, (cokernel.π_desc _ _ _).symm⟩

/-- The actual finite-affine Čech comparison intertwines all additive endomorphisms
of the original structure sheaf, including its structural coefficient action. -/
theorem finiteAffineCoverCechAddEquivStructureH1_naturality
    (R : Fin n → CommRingCat.{u}) (f : ∀ j, Spec (R j) ⟶ X)
    [∀ j, IsOpenImmersion (f j)] (hcover : (⨆ j, (f j).opensRange) = ⊤)
    (φ : ProjectiveH1.structureAb X ⟶ ProjectiveH1.structureAb X)
    (a : OpenCoverCechH1 (ProjectiveH1.structureAb X) (fun j => (f j).opensRange)) :
    letI := ProjectiveH1.structureHasExt X
    finiteAffineCoverCechAddEquivStructureH1 R f hcover
      (openCoverCechH1Map (fun j => (f j).opensRange) φ a) =
      Sheaf.H.map φ 1 (finiteAffineCoverCechAddEquivStructureH1 R f hcover a) := by
  let F := ProjectiveH1.structureAb X
  let T := injectiveCokernelResolution F
  let m := liftInjectiveCokernelResolution φ
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
  have hLocal (j : Fin n) : Function.Surjective (T.g.hom.app (op (f j).opensRange)) := by
    rw [← Scheme.Hom.image_top_eq_opensRange (f j)]
    exact ProjectiveH1.affineChart_surjective (f j) T.f T.g T.zero hT
  exact openCoverCechH1AddEquivNativeH1_naturality (fun j => (f j).opensRange)
    m hT hT hLocal hLocal hcover a

end AffineNaturality

end WP.AlgebraicGeometry.AffineH1
