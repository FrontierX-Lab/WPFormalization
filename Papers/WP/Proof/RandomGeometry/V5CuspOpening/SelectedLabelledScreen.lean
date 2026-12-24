import Papers.WP.Proof.RandomGeometry.V5CuspOpening.JointBadScreen
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCanonicalFibre

/-! In the one-waist P.3 disintegration the planar child has no finite
relabeling ambiguity. The actual group comparison retains every cusp and
the unique waist, with the unoriented peripheral convention of the cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w z

namespace WP.V5.DenseCapCount

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H) {g n k : ℕ}
  (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k))

local notation "D" => T.cut o.val
local notation "c" => originalCapOrbitChild T o

private theorem original_cap_cut_flip_false (hg : 1 ≤ g) (a : (D).Isomorphism D) :
    a.flip = fun _ => false := by
  let I := generalPlanarOrbitLabelIso T o
  exact generalPlanarStarCut_flip_eq_false g n 1 (fun _ => k) (generalPlanarOrbitLabel T o)
    (by omega) a.flip (I.symm.flipPreserves _ ⟨a.vertexEquiv,a.genus_eq,a.cusp_eq,a.edge_eq⟩)

/-- The physical-relabel comparison on the planar child of an original
one-waist cut fixes each of its original boundary positions. -/
theorem original_cap_cut_boundary_index_fixed (hg : 1 ≤ g) (a : (D).Isomorphism D)
    (j : Fin ((D).boundaryCount c)) :
    let h : a.vertexEquiv c = c :=
      original_cap_orbit_child_unique T hg o _
        ((a.genus_eq c).trans (original_cap_orbit_child_genus T o))
    Fin.cast (congrArg (D).boundaryCount h) (boundaryIndexRelabel D a c j) = j := by
  intro h
  have hFlip := original_cap_cut_flip_false T o hg a
  let b := (Fintype.equivFin ((D).Boundary c)).symm j
  have recastCusp (v : Fin (D).components) (hv : v = c)
      (p : Fin n) (hp : (D).cuspVertex p = v) :
      (hv ▸ Sum.inl ⟨p,hp⟩ : (D).Boundary c) = Sum.inl ⟨p,hp.trans hv⟩ := by
    subst v
    rfl
  have recastEdge (v : Fin (D).components) (hv : v = c)
      (p : Fin 1 × Fin 2) (hp : (D).edgeVertex p = v) :
      (hv ▸ Sum.inr ⟨p,hp⟩ : (D).Boundary c) = Sum.inr ⟨p,hp.trans hv⟩ := by
    subst v
    rfl
  have hB : h ▸ boundaryRelabel D a c b = b := by
    rcases b with p | p
    · exact recastCusp _ h _ _
    · unfold boundaryRelabel
      simp only [hFlip, Bool.false_eq_true, ite_false]
      exact recastEdge _ h _ _
  have hCast : ∀ (v : Fin (D).components) (hv : v = c) (b' : (D).Boundary v),
      Fin.cast (congrArg (D).boundaryCount hv) ((Fintype.equivFin ((D).Boundary v)) b') =
        (Fintype.equivFin ((D).Boundary c)) (hv ▸ b') := by
    intro v hv b'
    subst v
    rfl
  change Fin.cast (congrArg (D).boundaryCount h)
    ((Fintype.equivFin ((D).Boundary (a.vertexEquiv c))) (boundaryRelabel D a c b)) = j
  exact (hCast _ h _).trans ((congrArg (Fintype.equivFin ((D).Boundary c)) hB).trans
    (Equiv.apply_symm_apply _ _))

variable {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W)

local notation "st" => T.cut_stable o.val
local notation "rep" x:max => PieceRepresentation W D st x c
local notation "C" => @CutModuli _ _ _ _ _ _ W  _ _ D Slices st
local notation "peripheral" => pieceReference W D st c
open WP.V5.DecoratedCutCandidate (PeripheralDeckConjugate)

/-- Physical equivalence of two cut data sets compares the same ordered
original planar child. In particular its marked cusp positions and its
unique waist need no permutation before an intrinsic labelled test. -/
theorem original_cap_physical_relabel_same_peripherals (hg : 1 ≤ g)
    (t u : C) (h : PhysicalRelabel W Slices D st t u) :
    ∃ hL : u.1 = t.1,
      ∃ (rho sigma : rep t.1.val) (q : PSL2),
        representedBy W Slices D st t c rho ∧
        representedBy W Slices D st ⟨t.1,hL ▸ u.2⟩ c sigma ∧
        (BorderedWP.markedImage rho).val.group.map (MulAut.conj q).toMonoidHom =
          (BorderedWP.markedImage sigma).val.group ∧
        ∀ j : Fin ((D).boundaryCount c),
          PeripheralDeckConjugate (BorderedWP.markedImage sigma)
            (q * rho.val.hom ((peripheral).generator j) * q⁻¹)
            (sigma.val.hom ((peripheral).generator j)) := by
  obtain ⟨ht, t⟩ := t
  obtain ⟨hu, u⟩ := u
  obtain ⟨hL,a,hA⟩ := h
  change ht.val = hu.val at hL
  have hLength : ht = hu := Subtype.ext hL
  subst hu
  have hv : a.vertexEquiv c = c :=
    original_cap_orbit_child_unique T hg o _
      ((a.genus_eq c).trans (original_cap_orbit_child_genus T o))
  have hFin := original_cap_cut_boundary_index_fixed T o hg a
  dsimp only at hFin
  obtain ⟨rho,sigma,q,hr,hs,hd,hP⟩ := hA c
  have transport (v : Fin (D).components) (h : v = c)
      (J : Fin ((D).boundaryCount c) → Fin ((D).boundaryCount v))
      (hJ : ∀ j, Fin.cast (congrArg (D).boundaryCount h) (J j) = j)
      (sigma : PieceRepresentation W D st ht.val v)
      (hs : representedBy W Slices D st ⟨ht,u⟩ v sigma)
      (hd : (BorderedWP.markedImage rho).val.group.map (MulAut.conj q).toMonoidHom =
        (BorderedWP.markedImage sigma).val.group)
      (hP : ∀ j : Fin ((D).boundaryCount c),
        PeripheralDeckConjugate (BorderedWP.markedImage sigma)
          (q * rho.val.hom ((peripheral).generator j) * q⁻¹)
          (sigma.val.hom ((pieceReference W D st v).generator (J j)))) :
      ∃ sigma' : PieceRepresentation W D st ht.val c,
        representedBy W Slices D st ⟨ht,u⟩ c sigma' ∧
        (BorderedWP.markedImage rho).val.group.map (MulAut.conj q).toMonoidHom =
          (BorderedWP.markedImage sigma').val.group ∧
        ∀ j : Fin ((D).boundaryCount c),
          PeripheralDeckConjugate (BorderedWP.markedImage sigma')
            (q * rho.val.hom ((peripheral).generator j) * q⁻¹)
            (sigma'.val.hom ((peripheral).generator j)) := by
    subst v
    refine ⟨sigma,hs,hd,?_⟩
    intro j
    have hJ' : J j = j := hJ j
    simpa only [hJ'] using hP j
  obtain ⟨sigma',hs',hd',hP'⟩ :=
    transport _ hv (boundaryIndexRelabel D a c) hFin sigma hs hd hP
  exact ⟨rfl,rho,sigma',q,hr,hs',hd',hP'⟩

/-- A jointly measured test of the physical selected child can be
checked on its marked group and individually retained peripheral
classes, using the finite rigidity of the original one-waist orbit. -/
theorem original_cap_cut_joint_fibre_invariant (hg : 1 ≤ g)
    (E : Set (ℝ × PieceTotal W D st c))
    (hSame : ∀ x : PositiveLengths 1, ∀ (rho sigma : rep x.val) (q : PSL2),
      (BorderedWP.markedImage rho).val.group.map (MulAut.conj q).toMonoidHom =
        (BorderedWP.markedImage sigma).val.group →
      (∀ j : Fin ((D).boundaryCount c),
        PeripheralDeckConjugate (BorderedWP.markedImage sigma)
          (q * rho.val.hom ((peripheral).generator j) * q⁻¹)
          (sigma.val.hom ((peripheral).generator j))) →
      ((x.val 0, moduliSlice (peripheral) (cutLengthFace D x c)
          (BorderedWP.toModuli rho)) ∈ E ↔
        (x.val 0, moduliSlice (peripheral) (cutLengthFace D x c)
          (BorderedWP.toModuli sigma)) ∈ E)) :
    InvariantObservable W Slices D st (badCutChildTest Slices D st c
      (cutChildJointFibre Slices D st c E)) := by
  intro t u h
  obtain ⟨hL,rho,sigma,q,hr,hs,hD,hP⟩ :=
    original_cap_physical_relabel_same_peripherals T o Slices hg t u h
  obtain ⟨xt,t⟩ := t
  obtain ⟨xu,u⟩ := u
  change xu = xt at hL
  subst xu
  let e := (Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D xt c).nonnegative
  change e (BorderedWP.toModuli rho) = t c at hr
  change e (BorderedWP.toModuli sigma) = u c at hs
  have hEq : t c ∈ cutChildJointFibre Slices D st c E xt ↔
      u c ∈ cutChildJointFibre Slices D st c E xt := by
    change (xt.val 0,moduliSlice (peripheral) (cutLengthFace D xt c) (e.symm (t c))) ∈ E ↔
      (xt.val 0,moduliSlice (peripheral) (cutLengthFace D xt c) (e.symm (u c))) ∈ E
    rw [←hr,←hs,e.symm_apply_apply,e.symm_apply_apply]
    exact hSame xt rho sigma q hD hP
  classical
  change (if t c ∈ cutChildJointFibre Slices D st c E xt then (1:ℝ≥0∞) else 0) =
    (if u c ∈ cutChildJointFibre Slices D st c E xt then (1:ℝ≥0∞) else 0)
  exact if_congr hEq rfl rfl

end WP.V5.DenseCapCount
