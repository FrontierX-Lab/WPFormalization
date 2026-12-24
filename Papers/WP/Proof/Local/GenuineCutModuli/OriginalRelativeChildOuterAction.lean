import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedBasedCutTransport

/-! The original incident chamber action gives a well-defined child
outer class, independent of every chosen lift and compatible with
composition of original oriented cut markings. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource

variable {R : CofiniteSurfaceGroup} {n r : ℕ} (P : PeripheralSystem R.val n)
  (a : Fin r → PSLAxis R.val) (hS : IsSimpleCut R.val a) (i₀ : Fin r)
  {S : CofiniteSurfaceGroup} {m : ℕ} (Q : PeripheralSystem S.val m)
  (M : GeometricMarkingGroup P) (N : GeometricMarkingGroup Q)
  (v : Vertex R.val a)

local notation "Γ" => R.val
local notation "H" => componentStabilizer Γ a v
local notation "Transport" => OriginalOrientedBasedCutTransport R a

variable (jMap : Deck S.val ≃* componentStabilizer R.val a v) (K : ℍ ≃ₜ ℍ) (hK : IsotopicToIdentity K)
  (hJ : ∀ (g : Deck S.val) (z : ℍ), K ((g : PSL2) • z) = ((jMap g).val : PSL2) • K z)
  (hWords : ∀ i,
      (∃ j, pslConjugateOrInverse (P.generator j) (jMap (Q.generator i)).val) ∨
      (∃ j, pslConjugateOrInverse (a j).deck (jMap (Q.generator i)).val))

include hS hK hJ hWords in
private theorem original_child_based_geometric
    (f : M.geometricAut) (T : Transport f.val) (d : Deck Γ) (hd : T.chambers v = d • v) :
    GeometricMarkingChange Q
      ((jMap.trans (originalRelativeChamberMarking Γ a f.val T.chambers T.equivariant v d hd)).trans
        jMap.symm) := by
  let hc : GeometricMarkingChange P f.val := (M.geometric_mem f.val).mp f.property
  let F := hc.2.choose
  exact original_relative_chamber_marking_geometric Γ a hS f.val T.chambers T.equivariant
    T.conjugator v d hd P hc.1 F hc.2.choose_spec.1 hc.2.choose_spec.2 T.word
    (fun i b => T.incidence i b v) Q jMap K hK hJ hWords

include hS hK hJ hWords in
/-- The based action on the original child marked deck. -/
def originalRelativeChildAut
    (f : M.geometricAut) (T : Transport f.val) (d : Deck Γ) (hd : T.chambers v = d • v) :
    N.geometricAut :=
  ⟨(jMap.trans (originalRelativeChamberMarking Γ a f.val T.chambers T.equivariant v d hd)).trans jMap.symm,
    (N.geometric_mem _).mpr (original_child_based_geometric P a hS Q M v jMap K hK hJ hWords f T d hd)⟩

local notation "u" => originalRelativeChildAut P a hS Q M N v jMap K hK hJ hWords
local notation "q" => mappingClassOf Q N

private theorem childOuter_eq_of_inner_mul (x y : N.geometricAut) (d : Deck S.val)
    (h : y.val = MulAut.conj d * x.val) : q y = q x := by
  let I : N.geometricAut := ⟨MulAut.conj d,N.all_inner d⟩
  have hI : I ∈ N.inner := (N.inner_mem I).mpr ⟨d,rfl⟩
  let : N.inner.Normal := N.inner_normal
  have hp : q I = 1 := (QuotientGroup.eq_one_iff _).mpr hI
  have hy : y = I*x := Subtype.ext h
  rw [hy,map_mul,hp,one_mul]

/-- Changing the original return deck conjugates the child action
internally. All such changes have the same actual child outer class. -/
theorem originalRelativeChildOuter_change_deck
    (f : M.geometricAut) (T : Transport f.val) (b d : Deck Γ)
    (hb : T.chambers v = b • v) (hd : T.chambers v = d • v) :
    q (u f T b hb) = q (u f T d hd) := by
  obtain ⟨c,hc⟩ := originalRelativeChamberMarking_change_transport Γ a f.val T.chambers
    T.equivariant v d hd b hb
  refine childOuter_eq_of_inner_mul Q N (u f T d hd) (u f T b hb) (jMap.symm c) (MulEquiv.ext fun x => ?_)
  change jMap.symm ((originalRelativeChamberMarking Γ a f.val T.chambers T.equivariant v b hb) (jMap x)) =
    jMap.symm c * jMap.symm ((originalRelativeChamberMarking Γ a f.val T.chambers T.equivariant v d hd) (jMap x)) *
      (jMap.symm c)⁻¹
  rw [hc,map_mul,map_mul,map_inv]

include i₀ in
/-- The intrinsic child outer action of a fixed based ambient
automorphism is independent of every choice of cut transport. -/
theorem originalRelativeChildOuter_change_transport
    (f : M.geometricAut) (T U : Transport f.val)
    (b d : Deck Γ) (hb : T.chambers v = b • v) (hd : U.chambers v = d • v) :
    q (u f T b hb) = q (u f U d hd) := by
  have he := T.chambers_eq hS i₀ U
  have hb' : U.chambers v = b • v := he ▸ hb
  have hh : u f T b hb = u f U b hb' := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    apply jMap.injective
    rfl
  rw [hh]
  exact originalRelativeChildOuter_change_deck P a hS Q M N v jMap K hK hJ hWords f U b d hb' hd

/-- The actual based child action of a product is the product of the
actual based child actions with the composed return deck. -/
theorem originalRelativeChildAut_mul
    (f g : M.geometricAut) (T : Transport f.val) (U : Transport g.val)
    (b d : Deck Γ) (hb : T.chambers v = b • v) (hd : U.chambers v = d • v) :
    let h : (T.mul U).chambers v = (f.val d*b) • v := by
      change T.chambers (U.chambers v) = _
      rw [hd,T.equivariant,hb,mul_smul]
    u (f*g) (T.mul U) (f.val d*b) h = u f T b hb * u g U d hd := by
  intro h
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  apply jMap.injective
  let T₀ := originalRelativeChamberMarking Γ a f.val T.chambers T.equivariant v b hb
  let U₀ := originalRelativeChamberMarking Γ a g.val U.chambers U.equivariant v d hd
  let V₀ := originalRelativeChamberMarking Γ a (f*g).val (T.mul U).chambers (T.mul U).equivariant
    v (f.val d*b) h
  change jMap (jMap.symm (V₀ (jMap x))) =
    jMap (jMap.symm (T₀ (jMap (jMap.symm (U₀ (jMap x))))))
  simp only [jMap.apply_symm_apply]
  apply Subtype.ext
  change (f.val d*b)⁻¹ * f.val (g.val (jMap x).val) * (f.val d*b) =
    b⁻¹ * f.val (d⁻¹*g.val (jMap x).val*d) * b
  rw [map_mul,map_mul,map_inv]
  group

/-- A parent deck change of basepoint has trivial actual child
outer action, using its literal deck action to return to the chamber. -/
theorem originalRelativeChildAut_inner (d : Deck Γ) :
    u ⟨MulAut.conj d,M.all_inner d⟩ (OriginalOrientedBasedCutTransport.inner (a := a) d) d rfl = 1 := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  apply jMap.injective
  change jMap (jMap.symm _) = jMap x
  rw [jMap.apply_symm_apply]
  apply Subtype.ext
  change d⁻¹*(d*(jMap x).val*d⁻¹)*d = (jMap x).val
  group

end WP.V5.Local.CutTree
