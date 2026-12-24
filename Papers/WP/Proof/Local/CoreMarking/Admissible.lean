import Papers.WP.Proof.Local.CoreMarking.Ends

/-! The full mixed-admissibility conclusion is derived from ordinary actual
marked-cover/boundary data. In particular it is not a new compatibility field. -/
noncomputable section
set_option autoImplicit false
set_option linter.dupNamespace false
open Set
namespace WP.V5.Local.CoreMarking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
namespace CoreMarking
variable {R : CofiniteSurfaceGroup} {Gamma : SurfaceGroup} {a k : ℕ}
  {P : PeripheralSystem R.val (a+k)} {Q : PeripheralSystem Gamma a} {B : BoundarySystem Gamma k}
  (M : CoreMarking R Gamma P Q B)

lemma represented_surface_eq : representationImage R M.representation
    M.representation_discrete M.representation_torsionFree = Gamma := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  ext b
  change b ∈ M.representation.hom.range ↔ b ∈ Gamma.val.group
  rw [M.representation_range]

lemma mixedAdmissible
    (hcore : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty)
    (hfinite : BorderedWP.convexCoreArea Gamma ≠ ⊤) :
    BorderedWP.MixedAdmissible P (Fin.append (fun _ : Fin a => 0) B.lengths) M.representation where
  nonnegative i := by
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Fin.append_left,le_refl]
    · intro j
      simpa only [Fin.append_right] using le_of_lt (B.lengths_pos j)
  faithful := M.representation_faithful
  discrete := M.representation_discrete
  torsionFree := M.representation_torsionFree
  marking := M.hasGeometricMarking
  cusps b := by
    rw [M.cusp_classification b]
    constructor
    · rintro ⟨i,c,m,hm,he⟩
      exact ⟨Fin.castAdd k i,c,m,Fin.append_left _ _ i,hm,he⟩
    · rintro ⟨i,c,m,hzero,hm,he⟩
      revert hzero he
      refine Fin.addCases ?_ ?_ i
      · intro j _ he
        exact ⟨j,c,m,hm,he⟩
      · intro j hzero _
        have hpos := B.lengths_pos j
        rw [Fin.append_right] at hzero
        exact False.elim ((ne_of_gt hpos) hzero)
  boundary_axial i := by
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      simp only [Fin.append_left,lt_self_iff_false] at hj
    · intro j _
      exact M.boundary_axial j
  boundary_length i := by
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      simp only [Fin.append_left,lt_self_iff_false] at hj
    · intro j _
      simpa only [Fin.append_right] using M.boundary_length j
  boundary_frontier i := by
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      simp only [Fin.append_left,lt_self_iff_false] at hj
    · intro j _
      rw [M.representation_range]
      exact M.boundary_frontier j
  core_interior_nonempty := by rwa [M.representation_range]
  core_finite := by
    rw [M.represented_surface_eq]
    exact hfinite

/-- An actual point of the full auxiliary mixed-end marked moduli slice.
No old positive-L G measure or native metric-only orientation is identified. -/
def markedRepresentation
    (hcore : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty)
    (hfinite : BorderedWP.convexCoreArea Gamma ≠ ⊤) :
    BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) B.lengths) :=
  ⟨M.representation,M.mixedAdmissible hcore hfinite⟩

lemma markedImage_eq
    (hcore : (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty)
    (hfinite : BorderedWP.convexCoreArea Gamma ≠ ⊤) :
    BorderedWP.markedImage (M.markedRepresentation hcore hfinite)=Gamma :=
  M.represented_surface_eq

end CoreMarking
end WP.V5.Local.CoreMarking
