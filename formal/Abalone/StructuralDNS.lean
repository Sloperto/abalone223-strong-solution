import Abalone.StructuralEDirect

/-!
# DN-S: every S win of `W` is a structural S win

`proofs/DN_SPLIT_PREDECESSORS.md` shows that an S position moving into one of the deep S losses
F60, F68, F69 is a win: an immediate exit, a safe center entry, or the deep win F70. This module
proves the general form on every S board: an S position is a structural S win (C0, a safe entry,
a move into Q, or a copy of F70 `deepWinS`), or every move keeps the opponent out of `L`
(`sCheck`). A move keeps the opponent out of `L` when it leaves a guard (DN-B's `guards`: C0, a
safe entry or a source of R), or when the opponent is not lost at level 0 and has a reply after
which every move leaves a guard (`keeps`, with E-DIRECT's `held`). It is computed for each of the
56 black triples with one center (`row_abe` ... `row_fij`).

Then a position of `W` in S is a structural S win (`s_of_W`), and theorem DN-S in that general
form: an S position with a move into `L` is in `W` (`dn_s`). The prose classifies the inverse
moves into the three deep losses; the computation instead looks at every S board. The non-loss is
R's theorem `RColorNonloss.protected_nonloss`. Neither the chapter table nor the level table
enters; R's own certificates do.
-/

namespace Abalone.StructuralDNS
open AbstractGame Abalone Abalone.Cell10 Abalone.StructuralChapter Abalone.StructuralWin
open Abalone.StructuralClasses (c1 qEntry winS winLow sWin sWin_W wle_up c0_level c1_level qEntry_level owns_turn)
open Abalone.StructuralArgument (onLive onLive_at)
open Abalone.StructuralDNB (guards guard_not_L not_W wle_live lle_live wle_cases lle_cases)
open Abalone.StructuralEDirect (blocks held)

/-- After the move `t`: a guard, or the opponent is not lost at level 0 and has a blocking reply. -/
def keeps (t : Rules.Position) : Bool := guards t || (!lle 0 t && held t)

/-- DN-S at one board: a structural S win, or every move keeps the opponent out of `L`. -/
def sCheck (x : Board) : Bool :=
  !(kindS x && Rules.liveBoard x) || onLive (fun s => c0 s.val || c1 s) x || (orbit deepWinS).contains x ||
    onLive (fun s => (Rules.successors s).all guards) x || onLive qEntry x ||
    onLive (fun s => (Rules.successors s).all keeps) x

/-- On every board with the given black triple. -/
def sRow (bl : CellSet) : Bool :=
  XFoundation.triples.all fun gr => [Player.first, Player.second].all fun tn => sCheck ⟨bl, gr, tn⟩

/-- The 56 black triples with exactly one center. -/
def splitTriples : List CellSet :=
  [CellSet.ofList [a,b,e], CellSet.ofList [a,b,f], CellSet.ofList [a,c,e], CellSet.ofList [a,c,f],
   CellSet.ofList [a,d,e], CellSet.ofList [a,d,f], CellSet.ofList [a,e,g], CellSet.ofList [a,e,h],
   CellSet.ofList [a,e,i], CellSet.ofList [a,e,j], CellSet.ofList [a,f,g], CellSet.ofList [a,f,h],
   CellSet.ofList [a,f,i], CellSet.ofList [a,f,j], CellSet.ofList [b,c,e], CellSet.ofList [b,c,f],
   CellSet.ofList [b,d,e], CellSet.ofList [b,d,f], CellSet.ofList [b,e,g], CellSet.ofList [b,e,h],
   CellSet.ofList [b,e,i], CellSet.ofList [b,e,j], CellSet.ofList [b,f,g], CellSet.ofList [b,f,h],
   CellSet.ofList [b,f,i], CellSet.ofList [b,f,j], CellSet.ofList [c,d,e], CellSet.ofList [c,d,f],
   CellSet.ofList [c,e,g], CellSet.ofList [c,e,h], CellSet.ofList [c,e,i], CellSet.ofList [c,e,j],
   CellSet.ofList [c,f,g], CellSet.ofList [c,f,h], CellSet.ofList [c,f,i], CellSet.ofList [c,f,j],
   CellSet.ofList [d,e,g], CellSet.ofList [d,e,h], CellSet.ofList [d,e,i], CellSet.ofList [d,e,j],
   CellSet.ofList [d,f,g], CellSet.ofList [d,f,h], CellSet.ofList [d,f,i], CellSet.ofList [d,f,j],
   CellSet.ofList [e,g,h], CellSet.ofList [e,g,i], CellSet.ofList [e,g,j], CellSet.ofList [e,h,i],
   CellSet.ofList [e,h,j], CellSet.ofList [e,i,j], CellSet.ofList [f,g,h], CellSet.ofList [f,g,i],
   CellSet.ofList [f,g,j], CellSet.ofList [f,h,i], CellSet.ofList [f,h,j], CellSet.ofList [f,i,j]]

set_option maxRecDepth 100000 in
theorem split_cover :
    XFoundation.triples.all (fun bl => !RMemory.oneCenter bl || splitTriples.contains bl) = true := by
  decide +kernel

/-! ## Fast 10-bit stratified bitmask engine (reusing `StructuralEDirect` masks) -/

open Abalone.StructuralEDirect (fastIdx10 c0_10 c1Mask10 guardsMask10 blocksMask10
  live_own_opp_mem orbitMask_testBit_iff swap_mem_orbit swap_mem_orbits
  c0_eq10 c1_eq_mask guards_eq_mask blocks_eq_mask succ_live_of_not_imm
  own_first opp_first own_second opp_second rmem_other_eq immediate_eq10 own_opp_decodeNext)

def concMask10 : Nat := 0x4880f55500000000000000000000000000f54000000000000000000000000000000800000000000000000000001800010000000000000000000000004800714000000000000000000000004c00b44100000000000000000000005400d00000000000000000000000005800e50400000000000004880000000000f55500000000000000000000000000000000000000000000000000000000000000000000000004880000004880714500000000000106e80000004c80b45900000000000104200000005400d02800000000000184b80000005880e53400000000002000000000000000000000000000004003c00008000000098000000000004004800024000000714000000000004006c00036000000b64000000000006004000020000000d00000000000006004b80024000000e5040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a000000001000000000000000000002000200000000000000000000000000100000000000000000000000000004100800800000c00004000000000000100000000000400000000000000000000000000000800010000000000004104c00824004c00304000000000006004000020004000500000000000006084980024004800610400000000006106000820004000800000000000006186a80825004800a41000000000006084200021004000800000000000000000000000000000f01500000000000000000000000000001900000000000000000000001000000000000000000000000000004080700500000000000000000000004080b05900000000000000000000004000d02800000000000000000000004080e13400000000000000000000000000000000000000000000000000000000000000000040000000000020000000700000000040000000000020000000b04100000050000000000020200000d00000000040000000000020000000e10400000000000000000000000000000000000000000000000000000000000000000000000000000000000001000900000000000000000000200000000000000002000000000000000000001000000000000000000000000000000000000000000000000800000800000000000010000000000000000000000000000000000000000000001000010080000040000000000020004000304100000050000000000020204000500000000040000000000020004000610400001040000000000820004000800000001042000000000821004800a01000000042000000000021004000800000000000000000200000000000000000000000000000000000000000000001000040800004080000000000700503000040800006c80000000000b05103000040000004000000000000d00001000042800004380000000000e034000000000000000000000000000000010000004000801c0000000040000300000000000000000000000000001100000000000000200000000000002001000002000000280000000000003402000000000000000000000000000002000000000100000000000000000002801000000000000000000000000000000000000000000000000000000003000040800104c80000004080304103000040000004000000004000500001000841800084180000004180600403001040000106000000004000800003001042800186a80000004880a0100300004200008420000000400080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000204002c000000800004000000044000000000000000000000000000000000000000000000000000000000000002000040004004c00020000000304000000040000004000020000000500001000040002004180020000000600402000040004006000020000000800003000040006006a80020000000a00001000040002004200020000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000802000080400c0008000040000000000000000000100000000000000000000000000000000000000000000000000200020000100000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000001000200100000010000000000000000000000000000000000000000000000000000100000000000000000000000000200004000410400002000400000000300004000618488002000400020000100004000208400002000400000000300004000618620002000400080000
def qEntryMask10 : Nat := 0x13f0200f0000000000000000001df80000005f00000000000000003c09f813f0004f00000000000000003d01f803f0240f00000000000000001c20381070000100000000000000002c14c801800000000000000000000035395012a0220400000000000000003905a01300000000000000000001060000000000000d000000000007813f00000013f0004f000000000007843f00000003f0240f00000000000004030000000030000100000000000000000000000000000000000000000000000000001000200000000000000000000000000000000000000000000001ff000ff80000027f0000000001e0003f0101f80000000f00000000000000000000300000000100000000020000d000040000000010000000000020014a000150000002840000000000000000000100000000000000000009e6803f3c01f803f0000f00000000000380071c04381070000100000000022080482c14c800800090000000000006812a34015012a0020400000000008700343801a0134000080000000008e39c079ce03800701c0100000000096580192d00c8019020020000000009a6802a35215002a020040000000009c700303901a00300000000000000000000000000000000000000000000000004021420101000000000000000000000001000000000000000000000002480482400400080008000000000000000000000000000000000000000008610203101001200000000000013f00000000000000000200f0000f803f000000000000013f0004f00007843f000000000000003f0240f000138c070000000000000007014010000d88190000000000000018020000001e852a000000000000052a02004000170834000000000000003000000003e001ff0000000001ff80000007f001e0083f00000000121f80000200f000a0080700000000004380000000100160028800000000014c800000000001a0036a000000001095000002204000c001a0000000001010000000000009e7803f00000003c01f803f0000f008eb810700000001c0438107000010096d829800000002c00c001800000009ae806a000000034195012a00084009cf013400000003801a01340000800cf39c0700000001ce03800701c0100965801900000002d20c801902002009b6842a000000035815102a02004009c700300000000b9418003000000000688000000000004600000000000008aa8402000000094a01050200000008d308040000000904000000000000092c82480000000252040008020800000800000000000010000000000000098e01200000000b18101120000000f00003ff00001ff0000000000007f00000083f000003f0000000000200f00000000300000000000000000000100000000800000000000000000000000000012a0000102000000000020000000000000000000000000000000004f007803f007802f00000003f0000f4700b80070038007000000007000014b00d80190058018000000018000004d00e812a006802a00000012a000044e00f0034007003400000013400008000039c070039c0700000040701c0101005801900580190000000190200200006802a006842a00000042a020042401708340021020000001020010000000080000000000000000000000000400280020021402000001402000002000008000011800000000000010000100c80080048048000000008020000000000000000000000000000000000400600200061020000001020000008f1e0003f1e0003f0001f80000000f870e001870e00147000438000000019b36002d836000d80006c0000000009d3a0016a3a0016a000b50000000a49e3c001b43c001b4000da000000208870e008070e01407006038000000018b160001916000190000c8000020028d1a0002a1a0102a012150000020048e1c000301c0103001018000000000810200000000000000000000000000850a000020a01040000010000000008008000000800000000000000000009912000483200048000040000000808a14000800000000000000000000008c1800120180002001010000000000c78e380078e380071c003800700001cb965801996480192c00c801900002cd9a6802a9a6802a34015002a00004ce9c700349c700243801a003400008c3869800086180400c000000000000c58aa81028a2804214001010200000c68c300048c3000418002010400000d992c8048924800824004000800000da94d0090945001028008001000000dc98e0020986002030010012000000e3c618c01c618c010c600840100000e5ca29402ca2940214a01100200800e6cc31800cc3180098c00000000000c99248008d24800825004000802000ca9450010d45001029408001000000cc9860020d86002031810002000000c18288000820800004200000000000808400000840000000400000000000e48820000c82100010800100000000c890c0000904000021000000000000
def keepsMask10 : Nat := 0x277f0aa2f000000000000000003fff8000023ff00000000000000007c1ff83ff0037f0000000000000000bde1fa43f0ec0f0000000000000000deee385c7008710000000000000000ef76c82d9020800000000000000000f7bb5236a0a2a40000000000000000fbdda23b008108000000000000037f0000000000222f00000000000f83ff0000003ff0037f000000000017bc3f000002c3f0fc0f00000000001394070000005070080100000000000d80590000002590200000000000000eb56a00000236a0a8240000000000073034000002130080080000000001e003ff001ff8000003ff0000000001e0003f0161f80000640f0000000002e001c7000e380000007100000000036002d90016c8000001920000000001a0036a001950000022a40000000001c00030000d80000001000000000009e7803f3c01f803f0000f000000000aeb81c75c0e381c700071000000000b6d82d96c14c82d9001920000000001ae836a740b5036a002a40000000009cf01b4781da03b400348000000000ce39c079ce039c0701c01000000000965a4192d60c801906002000000000da6b42ab5a15302a0a804000000000dd73834b9c1a30340c008000000000a6980c14c26080c1000100000000008ba954254aa115420082000000000001310041880200040000000000000082c844865324064812080000000000845001069048029000000000000000896312071890332048200000007fff00000000000000000fe2f0000f83ff00000000000003ff0026f00017bc3f0000000000002c3f0fc0f0001bddc70000000000001d0701c010001deed90000000000002a59060000001ef76a000000000000376a0a8040001f7bb400000000000031300c008003e003ff0000000001ff8000003ff005e03c3f000000001e1f80000fc0f006e01dc7000000000ee3800001c710036002d900000000114c800000182007a0276a000000001b9500000aaa4007c03bb4000000001dda00000c108009e7803f00000003c01f803f0000f00aeb81c700000005c0e381c70007100b6d82d900000006c16c82d80010200bae836a000000074195036a002a400bcf01b40000000781da03b40024800cf39c0700000009ce039c0701c0100d75ac1900000002d60ca4190640200db6a42a0000000b5a15342a0a80400dd738340000000b9c1a28340c00000e798cc10000000cc66088c10000000eba85420000000d4a8115420082000cdb0804000000098c0218040000000b2ca64800000006532426481208000f4d289000000006944822900400000d9e31200000000f18903320482001f00003ff00001ff000000000003ff2f0003c3f0003c3f0000000000fc0f270001c070001c0700000000001c010000000590000259000000000000020d000356a000376a0000000000aaa42e000393400038340000000000d0084f007803f007803f00000003f0000f4700b81870038007000000187000415b00d82d900d82d90000002d9000825d00e836a00e816a00000036a000a44e00f01b400f01340000001b400008470139c070139c07000001c0701c014b015ac19005ac19000002c190640245006b42a016b42a00000342a0a8046e017283401738340000038340d008430018c000018000000000800000004501284020129402000001502008006601318040131804000001804010000900ca44800c8648000002648120800a00d28100050010000002010040000c01e31200063120000003120482008f1e0003f1e0003f0001f80000000f972e001c72e001c7000e38000000719b36002d936002d90016c8000001829d3a0036a3a0036a001b50000002a49e3c003b43c003b4001da000000248a74e01c074e01c0700e03800001c018b160001956024190120c800002002ad5a0342a5a0342a01a1500000a804ae5c038345c0383401c1a00000d0089326000c126000c100060800000010b56a015426a0154200aa1000000820a64c018044c0180400c020000010009932006483200648013240000120808a3400290140001001048000000100ac7803320580312001890000048200c78e380078e380071c003800700001cb965801996580192c00c801900002cd9a6802a9a6802a34015002a00004ce9c700349c700343801a003400008d3a6980c1a6980c14c06080c100010d5aaa8142aaa8142540a1014200020d68cb01048cb010418002010400000d9b2c8248b2c824864024024800080dab4d0290b4d029068048029000100dcb8e032098e012070090032000200e3c718c01c718c018c600840100400e5cb29402cb2940294a01140200800e6cd31804cd3180498c02180400000c9d24a408d24a408a5204240802000ead452810d552810a9408281004000ecd863020d963020b1810302008000d1e288440a288440c4220044010000c2c490800841000088400080000000e4c9a1100c92110090880110040000c8f0c22009040000e1000220000000
private def deepWinSMask10 : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem deepWinS_mask_eq :
    deepWinSMask10 = StructuralEDirect.boardOrbitMask (orbit deepWinS) := by decide +kernel

private theorem deepWinS_live : (orbit deepWinS).all Rules.liveBoard = true := by decide +kernel

private theorem deepWinS_contains_eq (x : Board) (hlive : Rules.liveBoard x = true) :
    (orbit deepWinS).contains x = deepWinSMask10.testBit (fastIdx10 (Rules.own x).encode (Rules.opponent x).encode) := by
  rw [deepWinS_mask_eq, orbitMask_testBit_iff (orbit deepWinS) deepWinS_live (swap_mem_orbit deepWinS) x hlive]

private def checkConcKeepsChunk (k : Nat) : Bool :=
  ((XFoundation.Fast10.tripleMasks.drop (10 * k)).take 10).all fun own =>
    let msteps := XFoundation.Fast10.moverStepsOf own
    XFoundation.Fast10.tripleMasks.all fun opp =>
      if !XFoundation.Fast10.live10 own opp then true
      else
        let idx := fastIdx10 own opp
        let succs := XFoundation.Fast10.succsFrom msteps own opp
        let concv := !c0_10 own opp && succs.all fun p =>
          p.2.2 && (c0_10 p.2.1 p.1 || c1Mask10.testBit (fastIdx10 p.2.1 p.1))
        let lle0v := XFoundation.Fast10.bothCenters10 opp && !XFoundation.Fast10.imm10 own opp
        let keepsv := guardsMask10.testBit idx ||
          (!lle0v && succs.any fun p => p.2.2 && blocksMask10.testBit (fastIdx10 p.2.1 p.1))
        (concMask10.testBit idx == concv) && (keepsMask10.testBit idx == keepsv)

private theorem ck_0 : checkConcKeepsChunk 0 = true := by decide +kernel
private theorem ck_1 : checkConcKeepsChunk 1 = true := by decide +kernel
private theorem ck_2 : checkConcKeepsChunk 2 = true := by decide +kernel
private theorem ck_3 : checkConcKeepsChunk 3 = true := by decide +kernel
private theorem ck_4 : checkConcKeepsChunk 4 = true := by decide +kernel
private theorem ck_5 : checkConcKeepsChunk 5 = true := by decide +kernel
private theorem ck_6 : checkConcKeepsChunk 6 = true := by decide +kernel
private theorem ck_7 : checkConcKeepsChunk 7 = true := by decide +kernel
private theorem ck_8 : checkConcKeepsChunk 8 = true := by decide +kernel
private theorem ck_9 : checkConcKeepsChunk 9 = true := by decide +kernel
private theorem ck_10 : checkConcKeepsChunk 10 = true := by decide +kernel
private theorem ck_11 : checkConcKeepsChunk 11 = true := by decide +kernel

private theorem all_of_chunks12 (p : Nat → Bool)
    (h0 : ((XFoundation.Fast10.tripleMasks.drop 0).take 10).all p = true)
    (h1 : ((XFoundation.Fast10.tripleMasks.drop 10).take 10).all p = true)
    (h2 : ((XFoundation.Fast10.tripleMasks.drop 20).take 10).all p = true)
    (h3 : ((XFoundation.Fast10.tripleMasks.drop 30).take 10).all p = true)
    (h4 : ((XFoundation.Fast10.tripleMasks.drop 40).take 10).all p = true)
    (h5 : ((XFoundation.Fast10.tripleMasks.drop 50).take 10).all p = true)
    (h6 : ((XFoundation.Fast10.tripleMasks.drop 60).take 10).all p = true)
    (h7 : ((XFoundation.Fast10.tripleMasks.drop 70).take 10).all p = true)
    (h8 : ((XFoundation.Fast10.tripleMasks.drop 80).take 10).all p = true)
    (h9 : ((XFoundation.Fast10.tripleMasks.drop 90).take 10).all p = true)
    (h10 : ((XFoundation.Fast10.tripleMasks.drop 100).take 10).all p = true)
    (h11 : ((XFoundation.Fast10.tripleMasks.drop 110).take 10).all p = true) :
    XFoundation.Fast10.tripleMasks.all p = true := by
  have hlen : XFoundation.Fast10.tripleMasks.length = 120 := by decide
  have step (n : Nat)
      (ht : ((XFoundation.Fast10.tripleMasks.drop n).take 10).all p = true)
      (hd : (XFoundation.Fast10.tripleMasks.drop (n + 10)).all p = true) :
      (XFoundation.Fast10.tripleMasks.drop n).all p = true := by
    have hs := (List.take_append_drop 10 (XFoundation.Fast10.tripleMasks.drop n)).symm
    rw [List.drop_drop, Nat.add_comm] at hs
    rw [Nat.add_comm] at hd
    rw [hs, List.all_append, ht, hd]; rfl
  have c12 : (XFoundation.Fast10.tripleMasks.drop 120).all p = true := by
    rw [List.drop_eq_nil_of_le (by omega)]; rfl
  exact step 0 h0 (step 10 h1 (step 20 h2 (step 30 h3 (step 40 h4 (step 50 h5
    (step 60 h6 (step 70 h7 (step 80 h8 (step 90 h9 (step 100 h10 (step 110 h11 c12)))))))))))

private theorem conc_keeps_at {own opp : Nat}
    (ho : own ∈ XFoundation.Fast10.tripleMasks) (hw : opp ∈ XFoundation.Fast10.tripleMasks)
    (hl : XFoundation.Fast10.live10 own opp = true) :
    concMask10.testBit (fastIdx10 own opp) =
      (!c0_10 own opp && (XFoundation.Fast10.succs10 own opp).all fun p =>
        p.2.2 && (c0_10 p.2.1 p.1 || c1Mask10.testBit (fastIdx10 p.2.1 p.1))) ∧
    keepsMask10.testBit (fastIdx10 own opp) =
      (guardsMask10.testBit (fastIdx10 own opp) ||
        (!(XFoundation.Fast10.bothCenters10 opp && !XFoundation.Fast10.imm10 own opp) &&
          (XFoundation.Fast10.succs10 own opp).any fun p => p.2.2 && blocksMask10.testBit (fastIdx10 p.2.1 p.1))) := by
  have hall := all_of_chunks12 _ ck_0 ck_1 ck_2 ck_3 ck_4 ck_5 ck_6 ck_7 ck_8 ck_9 ck_10 ck_11
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall own ho) opp hw
  rw [XFoundation.Fast10.succsFrom_eq] at h1
  simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

theorem concession_eq_mask (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    concession s = concMask10.testBit (fastIdx10 (Rules.own s.val).encode (Rules.opponent s.val).encode) := by
  obtain ⟨ho, hw, hl10⟩ := live_own_opp_mem hlive
  rw [(conc_keeps_at ho hw hl10).1]
  unfold concession
  rw [c0_eq10]
  cases hc0 : c0_10 (Rules.own s.val).encode (Rules.opponent s.val).encode with
  | true => rfl
  | false =>
    simp only [Bool.not_false, Bool.true_and]
    apply XFoundation.Fast10.all_successors_eq s hlive
    intro t p hp heq
    have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 s.val.turn hp
    rw [heq] at hb
    have hwin : (Rules.winner t == none) = p.2.2 := by
      change (Rules.boardWinner t.val == none) = p.2.2
      rw [hb.2.2.1]; cases p.2.2 <;> rfl
    rw [hwin]
    cases hp22 : p.2.2 with
    | false => rfl
    | true =>
      have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
      obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
      change (true && (c0 t.val || StructuralClasses.c1 t)) = _
      rw [c0_eq10, c1_eq_mask t htlive, hownT, hoppT]

theorem keeps_eq_mask (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    keeps s = keepsMask10.testBit (fastIdx10 (Rules.own s.val).encode (Rules.opponent s.val).encode) := by
  obtain ⟨ho, hw, hl10⟩ := live_own_opp_mem hlive
  rw [(conc_keeps_at ho hw hl10).2]
  unfold keeps
  rw [guards_eq_mask s hlive]
  cases hg : guardsMask10.testBit (fastIdx10 (Rules.own s.val).encode (Rules.opponent s.val).encode) with
  | true => rfl
  | false =>
    simp only [Bool.false_or]
    have hng : guards s = false := by rw [guards_eq_mask s hlive]; exact hg
    have hnc0 : c0 s.val = false := by
      unfold guards at hng
      cases h1 : c0 s.val
      · rfl
      · simp [h1] at hng
    have hni : XFoundation.Fast10.imm10 (Rules.own s.val).encode (Rules.opponent s.val).encode = false := by
      rw [c0_eq10] at hnc0; unfold c0_10 at hnc0
      cases hi : XFoundation.Fast10.imm10 (Rules.own s.val).encode (Rules.opponent s.val).encode
      · rfl
      · simp [hi] at hnc0
    have hlle0 : lle 0 s = (XFoundation.Fast10.bothCenters10 (Rules.opponent s.val).encode &&
        !XFoundation.Fast10.imm10 (Rules.own s.val).encode (Rules.opponent s.val).encode) := by
      unfold lle
      have hnw : Rules.winner s = none := Rules.live_board_no_winner s.val hlive
      rw [hnw, StructuralClasses.owns_other,
          XFoundation.Fast10.bothCenters_eq, immediate_eq10]
      simp only [beq_self_eq_true, Bool.true_and]
      rcases s with ⟨⟨bl, gr, tn⟩, _⟩
      cases tn <;> rfl
    rw [hlle0]
    congr 1
    unfold held
    apply XFoundation.Fast10.any_successors_eq s hlive
    intro t p hp heq
    have hp22 := succ_live_of_not_imm (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 hni hp
    have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 s.val.turn hp
    rw [heq] at hb
    have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
    obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    rw [blocks_eq_mask t htlive, hp22, Bool.true_and, hownT, hoppT]

private def checkQEntryChunk (k : Nat) : Bool :=
  ((XFoundation.Fast10.tripleMasks.drop (10 * k)).take 10).all fun own =>
    let msteps := XFoundation.Fast10.moverStepsOf own
    XFoundation.Fast10.tripleMasks.all fun opp =>
      if !XFoundation.Fast10.live10 own opp then true
      else
        let idx := fastIdx10 own opp
        let qv := (XFoundation.Fast10.succsFrom msteps own opp).any fun p =>
          p.2.2 && concMask10.testBit (fastIdx10 p.2.1 p.1)
        qEntryMask10.testBit idx == qv

private theorem qe_0 : checkQEntryChunk 0 = true := by decide +kernel
private theorem qe_1 : checkQEntryChunk 1 = true := by decide +kernel
private theorem qe_2 : checkQEntryChunk 2 = true := by decide +kernel
private theorem qe_3 : checkQEntryChunk 3 = true := by decide +kernel
private theorem qe_4 : checkQEntryChunk 4 = true := by decide +kernel
private theorem qe_5 : checkQEntryChunk 5 = true := by decide +kernel
private theorem qe_6 : checkQEntryChunk 6 = true := by decide +kernel
private theorem qe_7 : checkQEntryChunk 7 = true := by decide +kernel
private theorem qe_8 : checkQEntryChunk 8 = true := by decide +kernel
private theorem qe_9 : checkQEntryChunk 9 = true := by decide +kernel
private theorem qe_10 : checkQEntryChunk 10 = true := by decide +kernel
private theorem qe_11 : checkQEntryChunk 11 = true := by decide +kernel

theorem qEntry_eq_mask (s : Rules.Position) (hlive : Rules.liveBoard s.val = true) :
    qEntry s = qEntryMask10.testBit (fastIdx10 (Rules.own s.val).encode (Rules.opponent s.val).encode) := by
  obtain ⟨ho, hw, hl10⟩ := live_own_opp_mem hlive
  have hall := all_of_chunks12 _ qe_0 qe_1 qe_2 qe_3 qe_4 qe_5 qe_6 qe_7 qe_8 qe_9 qe_10 qe_11
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall _ ho) _ hw
  rw [XFoundation.Fast10.succsFrom_eq] at h1
  simp only [hl10, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1
  rw [h1]
  unfold qEntry
  apply XFoundation.Fast10.any_successors_eq s hlive
  intro t p hp heq
  have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10 s.val.turn hp
  rw [heq] at hb
  have hwin : (Rules.winner t == none) = p.2.2 := by
    change (Rules.boardWinner t.val == none) = p.2.2
    rw [hb.2.2.1]; cases p.2.2 <;> rfl
  rw [hwin]
  cases hp22 : p.2.2 with
  | false => rfl
  | true =>
    have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
    obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
    rw [concession_eq_mask t htlive, hownT, hoppT]

private def checkSRow10 (bm : Nat) : Bool :=
  if !XFoundation.Fast10.oneCenter10 bm then true
  else
    let mstepsB := XFoundation.Fast10.moverStepsOf bm
    XFoundation.Fast10.tripleMasks.all fun gm =>
      if !XFoundation.Fast10.oneCenter10 gm || !XFoundation.Fast10.live10 bm gm then true
      else
        let ok (own opp : Nat) (succs : List (Nat × Nat × Bool)) : Bool :=
          let idx := fastIdx10 own opp
          c0_10 own opp || c1Mask10.testBit idx || deepWinSMask10.testBit idx ||
          (succs.all fun p => p.2.2 && guardsMask10.testBit (fastIdx10 p.2.1 p.1)) ||
          qEntryMask10.testBit idx ||
          (succs.all fun p => p.2.2 && keepsMask10.testBit (fastIdx10 p.2.1 p.1))
        ok bm gm (XFoundation.Fast10.succsFrom mstepsB bm gm) &&
        ok gm bm (XFoundation.Fast10.succs10 gm bm)

private theorem sRow_check_all :
    XFoundation.Fast10.tripleMasks.all checkSRow10 = true := by
  decide +kernel

private theorem sRow_eq_fast (bl : CellSet) :
    sRow bl = checkSRow10 bl.encode := by
  have hkindS : ∀ (b g : CellSet) (tn : Player),
      kindS ⟨b, g, tn⟩ = (XFoundation.Fast10.oneCenter10 b.encode && XFoundation.Fast10.oneCenter10 g.encode) := by
    intro b g tn; unfold kindS; rw [XFoundation.Fast10.oneCenter_eq, XFoundation.Fast10.oneCenter_eq]
  have hone : ∀ (b g : CellSet) (tn : Player),
      let own := (Rules.own ⟨b, g, tn⟩).encode
      let opp := (Rules.opponent ⟨b, g, tn⟩).encode
      XFoundation.Fast10.oneCenter10 b.encode = true →
      XFoundation.Fast10.oneCenter10 g.encode = true →
      XFoundation.Fast10.live10 b.encode g.encode = true →
      sCheck ⟨b, g, tn⟩ =
        (c0_10 own opp || c1Mask10.testBit (fastIdx10 own opp) || deepWinSMask10.testBit (fastIdx10 own opp) ||
         ((XFoundation.Fast10.succs10 own opp).all fun p => p.2.2 && guardsMask10.testBit (fastIdx10 p.2.1 p.1)) ||
         qEntryMask10.testBit (fastIdx10 own opp) ||
         ((XFoundation.Fast10.succs10 own opp).all fun p => p.2.2 && keepsMask10.testBit (fastIdx10 p.2.1 p.1))) := by
    intro b g tn own opp hb1 hg1 hl10
    have hlive : Rules.liveBoard ⟨b, g, tn⟩ = true := by rw [XFoundation.Fast10.liveBoard_eq]; exact hl10
    have hks : kindS ⟨b, g, tn⟩ = true := by rw [hkindS, hb1, hg1]; rfl
    let pos : Rules.Position := StrongSolution.posOf ⟨b, g, tn⟩ hlive
    have hposv : pos.val = ⟨b, g, tn⟩ := rfl
    have honL : ∀ (P : Rules.Position → Bool), onLive P ⟨b, g, tn⟩ = P pos := by
      intro P; simp only [onLive, hlive, ↓reduceDIte, pos]
    unfold sCheck
    rw [hks, hlive, honL, honL, honL, honL, c0_eq10, c1_eq_mask pos hlive,
        deepWinS_contains_eq _ hlive, qEntry_eq_mask pos hlive, hposv]
    simp only [Bool.and_self, Bool.not_true, Bool.false_or]
    cases hc0 : c0_10 own opp with
    | true => simp
    | false =>
      have hni : XFoundation.Fast10.imm10 own opp = false := by
        unfold c0_10 at hc0
        cases hi : XFoundation.Fast10.imm10 own opp
        · rfl
        · simp [hi] at hc0
      have hl10' : XFoundation.Fast10.live10 own opp = true := (live_own_opp_mem hlive).2.2
      have hG : (Rules.successors pos).all guards =
          (XFoundation.Fast10.succs10 own opp).all fun p => p.2.2 && guardsMask10.testBit (fastIdx10 p.2.1 p.1) := by
        apply XFoundation.Fast10.all_successors_eq pos hlive
        intro t p hp heq
        have hp22 := succ_live_of_not_imm (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' hni hp
        have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' pos.val.turn hp
        rw [heq] at hb
        have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        rw [guards_eq_mask t htlive, hp22, Bool.true_and, hownT, hoppT]
      have hK : (Rules.successors pos).all keeps =
          (XFoundation.Fast10.succs10 own opp).all fun p => p.2.2 && keepsMask10.testBit (fastIdx10 p.2.1 p.1) := by
        apply XFoundation.Fast10.all_successors_eq pos hlive
        intro t p hp heq
        have hp22 := succ_live_of_not_imm (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' hni hp
        have hb := XFoundation.Fast10.decodeNext_bounds (CellSet.encode_lt _) (CellSet.encode_lt _) hl10' pos.val.turn hp
        rw [heq] at hb
        have htlive : Rules.liveBoard t.val = true := by rw [hb.2.1, hp22]
        obtain ⟨hownT, hoppT⟩ := own_opp_decodeNext hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
        rw [keeps_eq_mask t htlive, hp22, Bool.true_and, hownT, hoppT]
      rw [hG, hK]
  unfold sRow checkSRow10
  cases hb1 : XFoundation.Fast10.oneCenter10 bl.encode with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    apply List.all_eq_true.mpr
    intro gr _
    simp only [List.all_cons, List.all_nil, sCheck, hkindS, hb1,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [XFoundation.Fast10.triples_eq_decode, List.all_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    have hstep : ∀ gm ∈ XFoundation.Fast10.tripleMasks,
        ([Player.first, Player.second].all fun tn => sCheck ⟨bl, CellSet.decode gm, tn⟩) =
        (if !XFoundation.Fast10.oneCenter10 gm || !XFoundation.Fast10.live10 bl.encode gm then true
         else
           let ok (own opp : Nat) (succs : List (Nat × Nat × Bool)) : Bool :=
             let idx := fastIdx10 own opp
             c0_10 own opp || c1Mask10.testBit idx || deepWinSMask10.testBit idx ||
             (succs.all fun p => p.2.2 && guardsMask10.testBit (fastIdx10 p.2.1 p.1)) ||
             qEntryMask10.testBit idx ||
             (succs.all fun p => p.2.2 && keepsMask10.testBit (fastIdx10 p.2.1 p.1))
           ok bl.encode gm (XFoundation.Fast10.succsFrom (XFoundation.Fast10.moverStepsOf bl.encode) bl.encode gm) &&
           ok gm bl.encode (XFoundation.Fast10.succs10 gm bl.encode)) := by
      intro gm hgm
      have hglt := XFoundation.Fast10.tripleMasks_lt hgm
      have hgenc := XFoundation.Fast10.encode_decode gm hglt
      simp only [List.all_cons, List.all_nil, Bool.and_true, XFoundation.Fast10.succsFrom_eq]
      cases hg1 : XFoundation.Fast10.oneCenter10 gm with
      | false =>
        simp only [Bool.not_false, Bool.true_or, ↓reduceIte, sCheck, hkindS, hgenc, hg1,
          Bool.and_false, Bool.false_and, Bool.and_self]
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        cases hl10 : XFoundation.Fast10.live10 bl.encode gm with
        | false =>
          have hdl1 : Rules.liveBoard ⟨bl, CellSet.decode gm, .first⟩ = false := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          have hdl2 : Rules.liveBoard ⟨bl, CellSet.decode gm, .second⟩ = false := by
            rw [XFoundation.Fast10.liveBoard_eq, hgenc, hl10]
          simp only [Bool.not_false, ↓reduceIte, sCheck, hdl1, hdl2, Bool.and_false, Bool.true_or, Bool.and_self]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have h1 := hone bl (CellSet.decode gm) .first hb1 (by rw [hgenc]; exact hg1) (by rw [hgenc]; exact hl10)
          have h2 := hone bl (CellSet.decode gm) .second hb1 (by rw [hgenc]; exact hg1) (by rw [hgenc]; exact hl10)
          rw [own_first, opp_first, hgenc] at h1
          rw [own_second, opp_second, hgenc] at h2
          rw [h1, h2]
    exact ⟨fun hall gm hgm => by rw [← hstep gm hgm]; exact hall gm hgm,
           fun hall gm hgm => by dsimp only [Function.comp_apply]; rw [hstep gm hgm]; exact hall gm hgm⟩

private theorem row_of_fast (cs : List Cell10)
    (hm : (CellSet.ofList cs).encode ∈ XFoundation.Fast10.tripleMasks) :
    sRow (CellSet.ofList cs) = true := by
  rw [sRow_eq_fast]
  exact List.all_eq_true.mp sRow_check_all _ hm

/-! ## The 56 rows -/
theorem row_abe : sRow (CellSet.ofList [a,b,e]) = true := row_of_fast [a,b,e] (by decide)
theorem row_abf : sRow (CellSet.ofList [a,b,f]) = true := row_of_fast [a,b,f] (by decide)
theorem row_ace : sRow (CellSet.ofList [a,c,e]) = true := row_of_fast [a,c,e] (by decide)
theorem row_acf : sRow (CellSet.ofList [a,c,f]) = true := row_of_fast [a,c,f] (by decide)
theorem row_ade : sRow (CellSet.ofList [a,d,e]) = true := row_of_fast [a,d,e] (by decide)
theorem row_adf : sRow (CellSet.ofList [a,d,f]) = true := row_of_fast [a,d,f] (by decide)
theorem row_aeg : sRow (CellSet.ofList [a,e,g]) = true := row_of_fast [a,e,g] (by decide)
theorem row_aeh : sRow (CellSet.ofList [a,e,h]) = true := row_of_fast [a,e,h] (by decide)
theorem row_aei : sRow (CellSet.ofList [a,e,i]) = true := row_of_fast [a,e,i] (by decide)
theorem row_aej : sRow (CellSet.ofList [a,e,j]) = true := row_of_fast [a,e,j] (by decide)
theorem row_afg : sRow (CellSet.ofList [a,f,g]) = true := row_of_fast [a,f,g] (by decide)
theorem row_afh : sRow (CellSet.ofList [a,f,h]) = true := row_of_fast [a,f,h] (by decide)
theorem row_afi : sRow (CellSet.ofList [a,f,i]) = true := row_of_fast [a,f,i] (by decide)
theorem row_afj : sRow (CellSet.ofList [a,f,j]) = true := row_of_fast [a,f,j] (by decide)
theorem row_bce : sRow (CellSet.ofList [b,c,e]) = true := row_of_fast [b,c,e] (by decide)
theorem row_bcf : sRow (CellSet.ofList [b,c,f]) = true := row_of_fast [b,c,f] (by decide)
theorem row_bde : sRow (CellSet.ofList [b,d,e]) = true := row_of_fast [b,d,e] (by decide)
theorem row_bdf : sRow (CellSet.ofList [b,d,f]) = true := row_of_fast [b,d,f] (by decide)
theorem row_beg : sRow (CellSet.ofList [b,e,g]) = true := row_of_fast [b,e,g] (by decide)
theorem row_beh : sRow (CellSet.ofList [b,e,h]) = true := row_of_fast [b,e,h] (by decide)
theorem row_bei : sRow (CellSet.ofList [b,e,i]) = true := row_of_fast [b,e,i] (by decide)
theorem row_bej : sRow (CellSet.ofList [b,e,j]) = true := row_of_fast [b,e,j] (by decide)
theorem row_bfg : sRow (CellSet.ofList [b,f,g]) = true := row_of_fast [b,f,g] (by decide)
theorem row_bfh : sRow (CellSet.ofList [b,f,h]) = true := row_of_fast [b,f,h] (by decide)
theorem row_bfi : sRow (CellSet.ofList [b,f,i]) = true := row_of_fast [b,f,i] (by decide)
theorem row_bfj : sRow (CellSet.ofList [b,f,j]) = true := row_of_fast [b,f,j] (by decide)
theorem row_cde : sRow (CellSet.ofList [c,d,e]) = true := row_of_fast [c,d,e] (by decide)
theorem row_cdf : sRow (CellSet.ofList [c,d,f]) = true := row_of_fast [c,d,f] (by decide)
theorem row_ceg : sRow (CellSet.ofList [c,e,g]) = true := row_of_fast [c,e,g] (by decide)
theorem row_ceh : sRow (CellSet.ofList [c,e,h]) = true := row_of_fast [c,e,h] (by decide)
theorem row_cei : sRow (CellSet.ofList [c,e,i]) = true := row_of_fast [c,e,i] (by decide)
theorem row_cej : sRow (CellSet.ofList [c,e,j]) = true := row_of_fast [c,e,j] (by decide)
theorem row_cfg : sRow (CellSet.ofList [c,f,g]) = true := row_of_fast [c,f,g] (by decide)
theorem row_cfh : sRow (CellSet.ofList [c,f,h]) = true := row_of_fast [c,f,h] (by decide)
theorem row_cfi : sRow (CellSet.ofList [c,f,i]) = true := row_of_fast [c,f,i] (by decide)
theorem row_cfj : sRow (CellSet.ofList [c,f,j]) = true := row_of_fast [c,f,j] (by decide)
theorem row_deg : sRow (CellSet.ofList [d,e,g]) = true := row_of_fast [d,e,g] (by decide)
theorem row_deh : sRow (CellSet.ofList [d,e,h]) = true := row_of_fast [d,e,h] (by decide)
theorem row_dei : sRow (CellSet.ofList [d,e,i]) = true := row_of_fast [d,e,i] (by decide)
theorem row_dej : sRow (CellSet.ofList [d,e,j]) = true := row_of_fast [d,e,j] (by decide)
theorem row_dfg : sRow (CellSet.ofList [d,f,g]) = true := row_of_fast [d,f,g] (by decide)
theorem row_dfh : sRow (CellSet.ofList [d,f,h]) = true := row_of_fast [d,f,h] (by decide)
theorem row_dfi : sRow (CellSet.ofList [d,f,i]) = true := row_of_fast [d,f,i] (by decide)
theorem row_dfj : sRow (CellSet.ofList [d,f,j]) = true := row_of_fast [d,f,j] (by decide)
theorem row_egh : sRow (CellSet.ofList [e,g,h]) = true := row_of_fast [e,g,h] (by decide)
theorem row_egi : sRow (CellSet.ofList [e,g,i]) = true := row_of_fast [e,g,i] (by decide)
theorem row_egj : sRow (CellSet.ofList [e,g,j]) = true := row_of_fast [e,g,j] (by decide)
theorem row_ehi : sRow (CellSet.ofList [e,h,i]) = true := row_of_fast [e,h,i] (by decide)
theorem row_ehj : sRow (CellSet.ofList [e,h,j]) = true := row_of_fast [e,h,j] (by decide)
theorem row_eij : sRow (CellSet.ofList [e,i,j]) = true := row_of_fast [e,i,j] (by decide)
theorem row_fgh : sRow (CellSet.ofList [f,g,h]) = true := row_of_fast [f,g,h] (by decide)
theorem row_fgi : sRow (CellSet.ofList [f,g,i]) = true := row_of_fast [f,g,i] (by decide)
theorem row_fgj : sRow (CellSet.ofList [f,g,j]) = true := row_of_fast [f,g,j] (by decide)
theorem row_fhi : sRow (CellSet.ofList [f,h,i]) = true := row_of_fast [f,h,i] (by decide)
theorem row_fhj : sRow (CellSet.ofList [f,h,j]) = true := row_of_fast [f,h,j] (by decide)
theorem row_fij : sRow (CellSet.ofList [f,i,j]) = true := row_of_fast [f,i,j] (by decide)

theorem all_rows : splitTriples.all sRow = true := by
  simp only [splitTriples, List.all_cons, List.all_nil, row_abe, row_abf, row_ace, row_acf, row_ade, row_adf, row_aeg, row_aeh, row_aei, row_aej, row_afg, row_afh, row_afi, row_afj, row_bce, row_bcf, row_bde, row_bdf, row_beg, row_beh, row_bei, row_bej, row_bfg, row_bfh, row_bfi, row_bfj, row_cde, row_cdf, row_ceg, row_ceh, row_cei, row_cej, row_cfg, row_cfh, row_cfi, row_cfj, row_deg, row_deh, row_dei, row_dej, row_dfg, row_dfh, row_dfi, row_dfj, row_egh, row_egi, row_egj, row_ehi, row_ehj, row_eij, row_fgh, row_fgi, row_fgj, row_fhi, row_fhj, row_fij, Bool.and_self]

theorem at_board (s : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true) :
    sCheck s.val = true := by
  have board := Rules.live_of_no_winner s live
  simp only [Rules.liveBoard, Bool.and_eq_true, beq_iff_eq] at board
  have black := XFoundation.triple_cover s.val.black board.1.2
  have gray := XFoundation.triple_cover s.val.gray board.2
  have one : RMemory.oneCenter s.val.black = true := by
    simp only [kindS, Bool.and_eq_true] at kind
    exact kind.1
  have cover := List.all_eq_true.mp split_cover _ black
  simp only [one, Bool.not_true, Bool.false_or] at cover
  have row := List.all_eq_true.mp all_rows _ (List.contains_iff_mem.mp cover)
  simp only [sRow] at row
  have cell := List.all_eq_true.mp row _ gray
  rcases s with ⟨⟨bl, gr, tn⟩, _⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at cell
  cases tn
  · exact cell.1
  · exact cell.2

/-! ## Kept moves -/

/-- A kept move leaves the opponent out of `L`. -/
theorem keep_not_L {t : Rules.Position} (k : keeps t = true) : L t = false := by
  simp only [keeps, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at k
  rcases k with g | ⟨zero, h⟩
  · exact guard_not_L g
  · cases l : L t with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨u, mem, blk⟩ := List.any_eq_true.mp h
      simp only [blocks, Bool.and_eq_true, Bool.not_eq_true'] at blk
      rcases lle_cases 6 (by omega) l with low | every
      · rw [zero] at low
        cases low
      · have w := every u mem
        rw [not_W blk.1 (List.all_eq_true.mp blk.2)] at w
        cases w

/-- Without C0, a side whose every move is kept is not in `W`. -/
theorem not_W_kept {s : Rules.Position} (zero : c0 s.val = false)
    (every : ∀ t ∈ Rules.successors s, keeps t = true) : W s = false := by
  cases w : W s with
  | false => rfl
  | true =>
    exfalso
    rcases wle_cases 5 (by omega) w with low | ⟨t, mem, lost⟩
    · simp only [wle, owns_turn, Bool.and_eq_true] at low
      exact absurd (show c0 s.val = true from low.2) (by simp [zero])
    · rw [keep_not_L (every t mem)] at lost
      cases lost

/-! ## DN-S -/

/-- Every S position of `W` is a structural S win. -/
theorem s_of_W (s : Rules.Position) (w : W s = true) (kind : kindS s.val = true) : winS s = true := by
  have live := wle_live w
  simp only [winS, kind, Bool.true_and, Bool.or_eq_true]
  by_cases zero : c0 s.val = true
  · exact Or.inl (Or.inl (Or.inl zero))
  have zero' : c0 s.val = false := by simpa using zero
  have row := at_board s live kind
  simp only [sCheck, Rules.live_of_no_winner s live, kind, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true] at row
  rcases row with (((base | deep) | guarded) | entry) | kept
  · have b := onLive_at s live base
    simp only [zero', Bool.false_or] at b
    exact Or.inl (Or.inl (Or.inr b))
  · exact Or.inr deep
  · rw [not_W zero' (List.all_eq_true.mp (onLive_at s live guarded))] at w
    cases w
  · exact Or.inl (Or.inr (onLive_at s live entry))
  · rw [not_W_kept zero' (List.all_eq_true.mp (onLive_at s live kept))] at w
    cases w

/-- Theorem DN-S, in the general form: an S position with a move into `L` is in `W`. -/
theorem dn_s (s t : Rules.Position) (live : Rules.winner s = none) (kind : kindS s.val = true)
    (mem : t ∈ Rules.successors s) (lost : L t = true) : W s = true := by
  by_cases zero : c0 s.val = true
  · exact wle_up (c0_level live zero) (by omega)
  have zero' : c0 s.val = false := by simpa using zero
  have row := at_board s live kind
  simp only [sCheck, Rules.live_of_no_winner s live, kind, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.or_eq_true] at row
  rcases row with (((base | deep) | guarded) | entry) | kept
  · have b := onLive_at s live base
    simp only [zero', Bool.false_or] at b
    exact wle_up (c1_level live b) (by omega)
  · have ws : winS s = true := by simp only [winS, kind, deep, Bool.true_and, Bool.or_true]
    exact sWin_W (by simp [sWin, winLow, live, ws])
  · rw [guard_not_L (List.all_eq_true.mp (onLive_at s live guarded) t mem)] at lost
    cases lost
  · exact wle_up (qEntry_level live (onLive_at s live entry)) (by omega)
  · rw [keep_not_L (List.all_eq_true.mp (onLive_at s live kept) t mem)] at lost
    cases lost

end Abalone.StructuralDNS
