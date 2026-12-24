import Papers.WP.Proof.Local.RootedCutCover.Encoding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w z
namespace WP.V5.Stage1.RootedCutCover
open WP.External WP.Critical WP.V5.Stage1.CarrierCount
open scoped Classical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ}

/-- ALL original numerical cut classes and ALL their actual eligible roots. -/
abbrev EligibleOrbitRoot (M : ℕ) :=
  Σo : T.Orbit g n r, {c : Fin (T.cut o).components // c∈eligibleRoots (T.cut o) M}

def rawOrbit (o : T.Orbit g n r) :
    CutGraphOrbits.Orbits T (rawSkeleton (T.cut o)) (g:=g) (n:=n) :=
  ⟨o,⟨rawRealization (T.cut o)⟩⟩

def orbitRealization (o : T.Orbit g n r) : (rawSkeleton (T.cut o)).Realization (T.cut o) :=
  CutGraphOrbits.realization T _ (rawOrbit T o)

/-- This finite code uses the VERY realization in the original class
allocation. Root multiplicity is preserved even in symmetric cut graphs. -/
def classRootTemplate {M : ℕ} (a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M) :
    RootTemplate r M :=
  encode (T.cut a.1) M a.2.val a.2.property (T.cut_connected a.1) (orbitRealization T a.1)

/-- Ordinary fixed finite template plus ORIGINAL graph-orbit subtype. -/
abbrev CodedOrbit (M : ℕ) :=
  Σt : {t : RootTemplate r M // t.Valid}, CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n)

def encodeOrbitRoot {M : ℕ} (a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M) :
    CodedOrbit T (g:=g) (n:=n) (r:=r) M :=
  ⟨⟨classRootTemplate T a,encode_valid (T.cut a.1) M a.2.val a.2.property
    (T.cut_connected a.1) (orbitRealization T a.1) (T.cut_stable a.1)⟩,
    ⟨a.1,⟨rawRealization (T.cut a.1)⟩⟩⟩

@[simp] theorem encodeOrbitRoot_original {M : ℕ}
    (a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M) :
    (encodeOrbitRoot T a).2.val=a.1 := rfl

/-- Different actual roots of one class remain different entries. The
inverse realization recovers the ORIGINAL root; no Aut-fixed-root premise. -/
theorem encodeOrbitRoot_injective (M : ℕ) :
    Function.Injective (encodeOrbitRoot T (g:=g) (n:=n) (r:=r) (M:=M)) := by
  intro a b hab
  rcases a with ⟨o,c,hc⟩
  rcases b with ⟨p,d,hd⟩
  have hop := congrArg (fun a : CodedOrbit T (g:=g) (n:=n) (r:=r) M => a.2.val) hab
  change o=p at hop
  subst p
  have hr := congrArg (fun a : CodedOrbit T (g:=g) (n:=n) (r:=r) M => a.1.val.root.val) hab
  change ((orbitRealization T o).vertices c).val=((orbitRealization T o).vertices d).val at hr
  have hcd := (orbitRealization T o).vertices.injective (Fin.ext hr)
  subst d
  rfl

/-- The encoded ORIGINAL class really lies in the fixed root-genus and
root-cusp filter used by the existing complete source orbit sum. -/
theorem encodeOrbitRoot_allocation {M : ℕ}
    (a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M) :
    (CutGraphOrbits.allocation T (encodeOrbitRoot T a).1.val.skeleton (encodeOrbitRoot T a).2).1
        (encodeOrbitRoot T a).1.val.root=(encodeOrbitRoot T a).1.val.genus ∧
      cutCuspHistogram
        (CutGraphOrbits.allocation T (encodeOrbitRoot T a).1.val.skeleton (encodeOrbitRoot T a).2).2
        (encodeOrbitRoot T a).1.val.root=(encodeOrbitRoot T a).1.val.cuspCount := by
  constructor <;> rfl

end WP.V5.Stage1.RootedCutCover
