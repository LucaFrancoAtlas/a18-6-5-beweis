import ACSound
import A18.Exhaustive
import A18.SearchSound

/-! Composition with A18's independent enumeration specification.
For each search domain, the bit checker only needs one matrix, one initial
mask and the coverage proof. No leaf counts or list ordering hypotheses. -/
namespace AC
open A18

theorem enum_covered {C k U : Nat} {fetch : Nat → Code} {acc V S : Code}
    (h : Covered C fetch k U acc) (hg : good C U V = true)
    (hb : ∀ w ∈ V, Block w) (hn : V.Nodup) (hs : S ∈ enumerate k V) :
    ∃ i : Nat, (acc ++ S).Perm (fetch i) := by
  obtain ⟨hl,hp,ht⟩ := enumerate_sound hn hs
  exact covered_sound h hg hb ht hp hl

theorem anchors_of_roots {fetch : Nat → Code} (hfetch : ∀ i, Represented (fetch i))
    (roots : ∀ R ∈ Witness.reps, ∃ C U, good C U (prolong R) = true ∧
      Covered C fetch 11 U R) : AnchorObligation := by
  intro R hR S hs
  obtain ⟨C,U,hg,hc⟩ := roots R hR
  have hn : (prolong R).Nodup := (prolong_sorted R).imp (fun h => Nat.ne_of_lt h)
  obtain ⟨i,hi⟩ := enum_covered hc hg (fun _ hw => (mem_prolong.mp hw).1) hn hs
  obtain ⟨p,L,hp,hL,he⟩ := hfetch i
  exact ⟨p,L,hp,hL,(hi.map _).trans he⟩

/-- This transfer works for a second-link search with a separately
supplied and checked certificate for each lookup result. -/
theorem partners_of_root {F : Code} {C U : Nat} {fetch : Nat → Code}
    (hfetch : ∀ i, Certified F (fetch i))
    (hg : good C U (allowed F) = true) (hc : Covered C fetch 15 U []) :
    ∀ T ∈ enumerate 15 (allowed F), ∃ G, T.Perm G ∧ Certified F G := by
  intro T ht
  have hn : (allowed F).Nodup := (allowed_sorted F).imp (fun h => Nat.ne_of_lt h)
  obtain ⟨i,hi⟩ := enum_covered hc hg (fun _ hw => (mem_allowed.mp hw).1) hn ht
  exact ⟨fetch i,hi,hfetch i⟩

#print axioms anchors_of_roots
#print axioms partners_of_root
end AC
