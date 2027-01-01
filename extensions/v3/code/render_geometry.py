"""Optional figure renderer (Pillow); mathematical verification uses only stdlib."""
from pathlib import Path
import argparse
from PIL import Image, ImageDraw, ImageFont
from io_utils import guard_output_file

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path, default=ROOT / ".check/central_geometry.png")
out = guard_output_file(parser.parse_args().output)
out.parent.mkdir(parents=True, exist_ok=True)
im = Image.new("RGB", (1120, 520), "#FFFFFF")
d = ImageDraw.Draw(im)
font_path = "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"
bold_path = "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"
font = lambda n: ImageFont.truetype(font_path, n)
bold = lambda n: ImageFont.truetype(bold_path, n)
d.text((34, 24), "Sharp central-control bounds", font=bold(29), fill="#182738")
d.text((35, 66), "Both e and f are occupied by the same player.", font=font(18), fill="#4D5D6D")
xy = dict(zip("abcdefghij", [(0,0),(1,0),(2,0),(-1,1),(0,1),(1,1),(2,1),(-1,2),(0,2),(1,2)]))
pixel = {c: (165+130*(x+y/2), 160+112*y) for c,(x,y) in xy.items()}
for a, (x,y) in xy.items():
    for b,(u,v) in xy.items():
        if a < b and (u-x,v-y) in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)):
            d.line((*pixel[a],*pixel[b]), fill="#D3DDE6", width=3)
colors = {"corner": ("#E2F2ED", "#1E775F"),
          "middle": ("#E9ECFC", "#485FA1"), "side": ("#FFF0D5", "#9A6417")}
for c,(x,y) in pixel.items():
    if c in "ef":
        fill,outline,label = "#22384B", "#22384B", "#FFFFFF"
    else:
        kind = "corner" if c in "achj" else "middle" if c in "bi" else "side"
        fill,outline = colors[kind]; label=outline
    d.ellipse((x-31,y-31,x+31,y+31),fill=fill,outline=outline,width=2)
    d.text((x,y-2),c,font=bold(26),fill=label,anchor="mm")
d.line((554, 122, 554, 432), fill="#E3E8EE", width=2)
for idx,(kind,cells,pair) in enumerate((
    ("corner","a, c, h, j", "3 / 4 ply"),
    ("middle","b, i", "5 / 6 ply"),
    ("side","d, g", "7 / 8 ply"))):
    y=137+101*idx
    fill,outline=colors[kind]
    d.ellipse((591,y+5,613,y+27),fill=fill,outline=outline,width=2)
    d.text((630,y),"Third marble at "+cells,font=font(20),fill="#334657")
    d.text((630,y+32),pair,font=bold(28),fill=outline)
d.text((35,459),"Bounds: owner to move / opponent to move*",font=font(18),fill="#334657")
d.text((35,487),"* No immediate opponent ejection. Valid for all three no-move policies.",font=font(16),fill="#637180")
im.save(out)
print(out)
